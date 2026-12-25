#!/usr/bin/env python3
"""Pre-proof integrity checker for ANVIL -> Buri proof-carrying bundles (anvil-buri-bundle-1)."""
import argparse
import hashlib
import json
from pathlib import Path
import sys


def sha256_prefixed(data: bytes) -> str:
    return f"sha256:{hashlib.sha256(data).hexdigest()}"


def check_kl_sexp(text: str, label: str) -> None:
    if not text.strip():
        raise ValueError(f"{label} is empty")
    depth = 0
    in_str = False
    esc = False
    for ch in text:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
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

    check_kl_sexp(spec_bytes.decode("utf-8"), "spec.kl")
    check_kl_sexp(res_bytes.decode("utf-8"), "residual.kl")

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
