#!/usr/bin/env python3
"""Tests for ANVIL -> Buri bundle integrity checker (including negative mutation tests)."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts" / "anvil-check.py"


def run_checker(*args, expect_ok=True):
    res = subprocess.run([sys.executable, "-B", str(CHECKER), *map(str, args)],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if (res.returncode == 0) != expect_ok:
        raise SystemExit(f"anvil-check {args} exited {res.returncode} (expect_ok={expect_ok}):\n{res.stdout}")
    return res.stdout


def sha256_prefixed(data: bytes) -> str:
    return f"sha256:{hashlib.sha256(data).hexdigest()}"


def write_valid_bundle(bundle: Path) -> None:
    bundle.mkdir(parents=True, exist_ok=True)
    spec = b"(defun factor-fold (V1) (+ (* V1 2) (* V1 3)))\n"
    res = b"(defun factor-fold (V1) (* 5 V1))\n"
    (bundle / "spec.kl").write_bytes(spec)
    (bundle / "residual.kl").write_bytes(res)
    cert = {
        "format": "anvil-buri-bundle-1",
        "spec_kl": "spec.kl",
        "spec_kl_digest": sha256_prefixed(spec),
        "residual_kl": "residual.kl",
        "residual_kl_digest": sha256_prefixed(res),
        "targets": [{"fn": "factor-fold", "changed": True}],
    }
    (bundle / "certificate.json").write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")


with tempfile.TemporaryDirectory(prefix="buri-anvil-test-") as tmp:
    bundle = Path(tmp) / "factor-bundle"
    write_valid_bundle(bundle)

    # 1. Valid bundle passes.
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check, got:\n{out}")

    # 2. Tampered residual.kl is rejected (digest mismatch).
    orig_res = (bundle / "residual.kl").read_bytes()
    (bundle / "residual.kl").write_bytes(b"(defun factor-fold (V1) 0)\n")
    out = run_checker(bundle, expect_ok=False)
    if "residual.kl digest mismatch" not in out:
        raise SystemExit(f"expected residual.kl digest mismatch, got:\n{out}")
    (bundle / "residual.kl").write_bytes(orig_res)

    # 3. Shen bracket syntax '[' in residual.kl (even with updated digest) is rejected.
    bad_res = b"[defun factor-fold [V1] [* 5 V1]]\n"
    (bundle / "residual.kl").write_bytes(bad_res)
    cert = json.loads((bundle / "certificate.json").read_text(encoding="utf-8"))
    cert["residual_kl_digest"] = sha256_prefixed(bad_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=False)
    if "Shen bracket" not in out:
        raise SystemExit(f"expected Shen bracket rejection, got:\n{out}")

    # 4. Phase 5 RV64GC subset gate rejects excluded primitives in residual.kl.
    excluded_res = b"(defun factor-fold (V1) (eval-kl V1))\n"
    (bundle / "residual.kl").write_bytes(excluded_res)
    cert["residual_kl_digest"] = sha256_prefixed(excluded_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=False)
    if "excluded from RV64GC verification lane" not in out:
        raise SystemExit(f"expected RV64GC subset gate rejection, got:\n{out}")

    # 5. Higher-order reference (fn eval-kl) in residual.kl is rejected.
    ho_res = b"(defun factor-fold (V1) ((fn eval-kl) V1))\n"
    (bundle / "residual.kl").write_bytes(ho_res)
    cert["residual_kl_digest"] = sha256_prefixed(ho_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=False)
    if "excluded from RV64GC verification lane" not in out:
        raise SystemExit(f"expected higher-order RV64GC rejection, got:\n{out}")

    # 6. Valid Shen string ending in backslash is accepted (backslash is NOT an escape in Shen).
    bs_res = b'(defun factor-fold (V1) (do "foo\\" (* 5 V1)))\n'
    (bundle / "residual.kl").write_bytes(bs_res)
    cert["residual_kl_digest"] = sha256_prefixed(bs_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check for backslash-terminated string, got:\n{out}")

    # 7. Tampered entry.kl (when entry_kl_digest is present) is rejected.
    entry = b"(defun factor-fold (V1) (* 5 V1))\n"
    (bundle / "entry.kl").write_bytes(b"(defun factor-fold (V1) 0)\n")
    cert["entry_kl"] = "entry.kl"
    cert["entry_kl_digest"] = sha256_prefixed(entry)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=False)
    if "entry.kl digest mismatch" not in out:
        raise SystemExit(f"expected entry.kl digest mismatch, got:\n{out}")

    # 8. Valid cert.kl passes; tampered cert.kl digest is rejected.
    write_valid_bundle(bundle)
    (bundle / "entry.kl").unlink(missing_ok=True)
    cert_kl = (
        b"(cert-v1 (target factor-fold "
        b"(hop sc (defun factor-fold (V1) (+ (* V1 2) (* V1 3))) "
        b"(defun factor-fold (V1) (+ (* 2 V1) (* 3 V1))))))\n"
    )
    (bundle / "cert.kl").write_bytes(cert_kl)
    cert = json.loads((bundle / "certificate.json").read_text(encoding="utf-8"))
    cert["cert_kl"] = "cert.kl"
    cert["cert_kl_digest"] = sha256_prefixed(cert_kl)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check with valid cert.kl, got:\n{out}")

    (bundle / "cert.kl").write_bytes(b"(cert-v1 (target factor-fold))\n")
    out = run_checker(bundle, expect_ok=False)
    if "cert.kl digest mismatch" not in out:
        raise SystemExit(f"expected cert.kl digest mismatch, got:\n{out}")

print("PASS tests/anvil_bundle.py")
