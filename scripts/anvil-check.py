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


def check_rv64_subset(text: str, label: str) -> None:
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
        i = k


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
        elif ch == "[":
            raise ValueError(f"{label} contains Shen bracket '['; expected parenthesized KLambda")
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
    if not stripped.startswith("(cert-v1"):
        raise ValueError("cert.kl must start with (cert-v1")
    depth = 0
    in_str = False
    for ch in text:
        if in_str:
            if ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "[":
            raise ValueError("cert.kl contains Shen bracket '['; expected parenthesized S-expression")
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
    check_rv64_subset(res_text, "residual.kl")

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
