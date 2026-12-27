#!/usr/bin/env python3
"""Pre-proof integrity checker for ANVIL -> Buri proof-carrying bundles (anvil-buri-bundle-1)."""
import argparse
import hashlib
import json
from pathlib import Path
import sys


def sha256_prefixed(data: bytes) -> str:
    return f"sha256:{hashlib.sha256(data).hexdigest()}"


EXCLUDED_SHEN_JIT_PREFIXES = (
    "shen-jit.ffi-",
    "shen-jit.ptr-",
    "shen-jit.thread-",
    "shen-jit.mmap-",
    "shen-jit.handle-",
    "shen-jit.native-",
    "shen-jit.save-executable",
    "shen-jit.save-closed",
    "shen-jit.s32",
    "shen-jit.u32",
    "shen-jit.s64",
    "shen-jit.u64",
    "shen-jit.f32",
    "shen-jit.f64",
)

EXCLUDED_KL_OPS = frozenset({
    "eval",
    "eval-kl",
    "load",
    "open",
    "close",
    "write-to-file",
})

# Exact 36 primitives from hol4/buriKLSyntaxScript.sml (all_prims_def).
ALL_KL_PRIMS = frozenset({
    "intern",
    "pos", "tlstr", "cn", "str", "string?", "n->string", "string->n",
    "set", "value",
    "simple-error", "error-to-string",
    "cons", "hd", "tl", "cons?",
    "=", "eval-kl",
    "absvector", "address->", "<-address", "absvector?",
    "write-byte", "read-byte", "open", "close",
    "get-time",
    "+", "-", "*", "/", ">", "<", ">=", "<=", "number?",
})

# Exact 10 special forms from hol4/buriKLSyntaxScript.sml (all_specials_def).
ALL_KL_SPECIALS = frozenset({
    "if", "and", "or", "cond", "trap-error",
    "defun", "lambda", "let", "freeze", "type",
})

# Broad prefixes and runtime I/O/system/eval ops blocked across all tokens in residual.kl.
EXCLUDED_RESIDUAL_PREFIXES = (
    "shen-jit.",
    "shen.",
)

EXCLUDED_RESIDUAL_OPS = frozenset({
    "read-file", "delete-file", "pr", "nl", "cd", "destroy",
    "stinput", "stoutput", "thaw", "eval-without-macros", "system",
    "open", "close", "write-to-file", "load", "eval", "eval-kl",
})

# Additional ShenOSKernel/Buri helpers allowed in residual.kl.
EXTRA_ALLOWED_RESIDUAL_OPS = frozenset({
    "shen.f-error",
    "append",
})


def _is_excluded_residual_op(op: str) -> bool:
    if op == "shen.f-error":
        return False
    return op in EXCLUDED_RESIDUAL_OPS or any(op.startswith(p) for p in EXCLUDED_RESIDUAL_PREFIXES)


def parse_kl_forms(text: str, label: str) -> list:
    """Parse parenthesized KLambda into nested lists and ('str'|'sym', val) atoms."""
    tokens = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch in ' \t\r\n':
            i += 1
            continue
        if ch in '[]':
            raise ValueError(f"{label} contains Shen bracket {ch!r}; expected parenthesized KLambda")
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 1
            if j >= n:
                raise ValueError(f"{label} has an unterminated string literal")
            tokens.append(("str", text[i + 1:j]))
            i = j + 1
            continue
        if ch in '()':
            tokens.append(("paren", ch))
            i += 1
            continue
        k = i
        while k < n and text[k] not in ' \t\r\n()[]"':
            k += 1
        tokens.append(("sym", text[i:k]))
        i = k

    stack: list[list] = [[]]
    for kind, val in tokens:
        if kind == "paren":
            if val == "(":
                node: list = []
                stack[-1].append(node)
                stack.append(node)
            else:
                if len(stack) == 1:
                    raise ValueError(f"{label} has unbalanced closing ')'")
                stack.pop()
        else:
            stack[-1].append((kind, val))
    if len(stack) != 1:
        raise ValueError(f"{label} has unbalanced parentheses (depth={len(stack) - 1})")
    return stack[0]


def check_residual_allowlist(text: str, label: str) -> None:
    """Verify every call-head operator in residual.kl is in Buri's verified KLambda allowlist."""
    forms = parse_kl_forms(text, label)
    local_defuns: set[str] = set()
    for form in forms:
        if (
            isinstance(form, list)
            and len(form) == 4
            and form[0] == ("sym", "defun")
            and isinstance(form[1], tuple)
            and form[1][0] == "sym"
        ):
            local_defuns.add(form[1][1])

    allowed = (ALL_KL_PRIMS | ALL_KL_SPECIALS | EXTRA_ALLOWED_RESIDUAL_OPS | local_defuns) - EXCLUDED_RESIDUAL_OPS

    def check_op_not_excluded(op: str) -> None:
        if _is_excluded_residual_op(op) or op in EXCLUDED_KL_OPS or any(op.startswith(p) for p in EXCLUDED_SHEN_JIT_PREFIXES):
            raise ValueError(f"{label} uses primitive excluded from RV64GC verification lane: {op!r}")

    def check_expr(node, bound: frozenset[str], *, top_level: bool = False) -> None:
        if isinstance(node, tuple):
            return
        if not node:
            return
        head = node[0]
        args = node[1:]
        if isinstance(head, tuple) and head[0] == "sym":
            op = head[1]
            check_op_not_excluded(op)
            if op == "defun":
                if not top_level:
                    raise ValueError(f"{label} has nested defun form; defun is only allowed at top level")
                if len(node) != 4:
                    raise ValueError(f"{label} has malformed defun form")
                fname_node = args[0]
                if not (isinstance(fname_node, tuple) and fname_node[0] == "sym"):
                    raise ValueError(f"{label} has malformed defun name; expected symbol")
                check_op_not_excluded(fname_node[1])
                params_node = args[1]
                if not isinstance(params_node, list):
                    raise ValueError(f"{label} has malformed defun parameter list")
                params_list: list[str] = []
                for p in params_node:
                    if not (isinstance(p, tuple) and p[0] == "sym"):
                        raise ValueError(f"{label} has malformed defun parameter; expected symbol")
                    params_list.append(p[1])
                check_expr(args[2], bound | frozenset(params_list))
                return
            if op == "lambda":
                if len(node) != 3:
                    raise ValueError(f"{label} has malformed lambda form")
                param = args[0]
                if not (isinstance(param, tuple) and param[0] == "sym"):
                    raise ValueError(f"{label} has malformed lambda parameter; expected symbol")
                check_expr(args[1], bound | {param[1]})
                return
            if op == "let":
                if len(node) != 4:
                    raise ValueError(f"{label} has malformed let form")
                binder = args[0]
                if not (isinstance(binder, tuple) and binder[0] == "sym"):
                    raise ValueError(f"{label} has malformed let binder; expected symbol")
                check_expr(args[1], bound)
                check_expr(args[2], bound | {binder[1]})
                return
            if op == "cond":
                for clause in args:
                    if not isinstance(clause, list) or len(clause) != 2:
                        raise ValueError(f"{label} has malformed cond clause")
                    check_expr(clause[0], bound)
                    check_expr(clause[1], bound)
                return
            if op == "trap-error":
                if len(node) != 3:
                    raise ValueError(f"{label} has malformed trap-error form")
                check_expr(args[0], bound)
                handler = args[1]
                if isinstance(handler, list) and handler and handler[0] == ("sym", "lambda"):
                    check_expr(handler, bound)
                elif isinstance(handler, tuple) and handler[0] == "sym" and (handler[1] in bound or handler[1] in allowed):
                    check_op_not_excluded(handler[1])
                else:
                    raise ValueError(f"{label} has invalid trap-error handler; expected lambda, allowlisted operator, or bound variable")
                return
            if op == "type":
                if len(node) != 3:
                    raise ValueError(f"{label} has malformed type form")
                check_expr(args[0], bound)
                return
            if op in {"if", "and", "or", "freeze"}:
                for a in args:
                    check_expr(a, bound)
                return
            if op not in bound and op not in allowed:
                raise ValueError(f"{label} uses unverified/unknown operator outside RV64GC KLambda allowlist: {op!r}")
            for a in args:
                check_expr(a, bound)
        else:
            check_expr(head, bound)
            for a in args:
                check_expr(a, bound)

    for form in forms:
        check_expr(form, frozenset(), top_level=True)


def check_rv64_subset(text: str, label: str, *, enforce_allowlist: bool = False) -> None:
    """Phase 5 gate: reject primitives excluded from Buri's shen-jit RV64GC verification lane."""
    # Check every symbol token outside string literals (in Shen, '\\' is NOT an escape inside strings).
    in_str = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch in ' \t\r\n()[]':
            i += 1
            continue
        k = i
        while k < n and text[k] not in ' \t\r\n()[]"':
            k += 1
        op = text[i:k]
        if op in EXCLUDED_KL_OPS or any(op.startswith(p) for p in EXCLUDED_SHEN_JIT_PREFIXES):
            raise ValueError(f"{label} uses primitive excluded from RV64GC verification lane: {op!r}")
        if enforce_allowlist and _is_excluded_residual_op(op):
            raise ValueError(f"{label} uses primitive excluded from RV64GC verification lane: {op!r}")
        i = k
    if enforce_allowlist:
        check_residual_allowlist(text, label)


def check_kl_sexp(text: str, label: str) -> None:
    if not text.strip():
        raise ValueError(f"{label} is empty")
    depth = 0
    in_str = False
    for ch in text:
        if in_str:
            if ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "[]":
            raise ValueError(f"{label} contains Shen bracket {ch!r}; expected parenthesized KLambda")
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                raise ValueError(f"{label} has unbalanced closing ')'")
    if in_str:
        raise ValueError(f"{label} has an unterminated string literal")
    if depth != 0:
        raise ValueError(f"{label} has unbalanced parentheses (depth={depth})")
    if "(defun " not in text:
        raise ValueError(f"{label} contains no (defun ...) definitions")


def check_cert_kl(text: str) -> None:
    stripped = text.strip()
    if not stripped:
        raise ValueError("cert.kl is empty")
    if not any(
        stripped.startswith(hdr)
        and (len(stripped) == len(hdr) or stripped[len(hdr)] in " \t\r\n()")
        for hdr in ("(cert-v1", "(cert-v2")
    ):
        raise ValueError("cert.kl must start with (cert-v1 or (cert-v2")
    depth = 0
    in_str = False
    for ch in text:
        if in_str:
            if ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "[]":
            raise ValueError(f"cert.kl contains Shen bracket {ch!r}; expected parenthesized S-expression")
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                raise ValueError("cert.kl has unbalanced closing ')'")
    if in_str:
        raise ValueError("cert.kl has an unterminated string literal")
    if depth != 0:
        raise ValueError(f"cert.kl has unbalanced parentheses (depth={depth})")


def check_bundle(bundle_dir: Path, source_override: Path | None = None) -> dict:
    spec_path = bundle_dir / "spec.kl"
    res_path = bundle_dir / "residual.kl"
    cert_path = bundle_dir / "certificate.json"
    for p in (spec_path, res_path, cert_path):
        if not p.is_file():
            raise ValueError(f"missing required bundle file: {p}")

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    if cert.get("format") != "anvil-buri-bundle-1":
        raise ValueError(f"unsupported bundle format: {cert.get('format')!r}")

    spec_bytes = spec_path.read_bytes()
    res_bytes = res_path.read_bytes()

    expected_spec = cert.get("spec_kl_digest", "")
    actual_spec = sha256_prefixed(spec_bytes)
    if expected_spec != actual_spec:
        raise ValueError(f"spec.kl digest mismatch: expected {expected_spec!r}, got {actual_spec!r}")

    expected_res = cert.get("residual_kl_digest", "")
    actual_res = sha256_prefixed(res_bytes)
    if expected_res != actual_res:
        raise ValueError(f"residual.kl digest mismatch: expected {expected_res!r}, got {actual_res!r}")

    if source_override is not None:
        expected_src = cert.get("source_digest", "")
        actual_src = sha256_prefixed(source_override.read_bytes())
        if expected_src != actual_src:
            raise ValueError(f"source digest mismatch: expected {expected_src!r}, got {actual_src!r}")

    spec_text = spec_bytes.decode("utf-8")
    res_text = res_bytes.decode("utf-8")
    check_kl_sexp(spec_text, "spec.kl")
    check_kl_sexp(res_text, "residual.kl")
    check_rv64_subset(res_text, "residual.kl", enforce_allowlist=True)

    if "entry_kl" in cert or "entry_kl_digest" in cert:
        entry_path = bundle_dir / "entry.kl"
        if not entry_path.is_file():
            raise ValueError(f"missing required bundle file: {entry_path}")
        entry_bytes = entry_path.read_bytes()
        expected_entry = cert.get("entry_kl_digest", "")
        actual_entry = sha256_prefixed(entry_bytes)
        if expected_entry != actual_entry:
            raise ValueError(f"entry.kl digest mismatch: expected {expected_entry!r}, got {actual_entry!r}")
        entry_text = entry_bytes.decode("utf-8")
        check_kl_sexp(entry_text, "entry.kl")
        check_rv64_subset(entry_text, "entry.kl")

    if "cert_kl" in cert or "cert_kl_digest" in cert:
        cert_kl_path = bundle_dir / "cert.kl"
        if not cert_kl_path.is_file():
            raise ValueError(f"missing required bundle file: {cert_kl_path}")
        cert_kl_bytes = cert_kl_path.read_bytes()
        expected_cert_kl = cert.get("cert_kl_digest", "")
        actual_cert_kl = sha256_prefixed(cert_kl_bytes)
        if expected_cert_kl != actual_cert_kl:
            raise ValueError(f"cert.kl digest mismatch: expected {expected_cert_kl!r}, got {actual_cert_kl!r}")
        check_cert_kl(cert_kl_bytes.decode("utf-8"))

    targets = cert.get("targets")
    if not isinstance(targets, list) or not targets:
        raise ValueError("certificate.json must list at least one target")

    return cert


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify an ANVIL -> Buri proof-carrying bundle.")
    parser.add_argument("bundle", type=Path, help="Path to anvil-buri-bundle-1 directory")
    parser.add_argument("--source", type=Path, default=None, help="Optional source .shen file to verify digest")
    args = parser.parse_args()
    try:
        cert = check_bundle(args.bundle, args.source)
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        print(f"FAIL anvil-check: {exc}", file=sys.stderr)
        return 1
    fns = ", ".join(t.get("fn", "?") for t in cert["targets"])
    print(f"PASS anvil-check {args.bundle} ({fns})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
