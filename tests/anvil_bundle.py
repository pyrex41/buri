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
    bs_res = b'(defun factor-fold (V1) (let V0 "foo\\" (* 5 V1)))\n'
    (bundle / "residual.kl").write_bytes(bs_res)
    cert["residual_kl_digest"] = sha256_prefixed(bs_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check for backslash-terminated string, got:\n{out}")

    # 6b. Unknown/unverified operator in residual.kl is rejected by the all_prims allowlist.
    unk_res = b"(defun factor-fold (V1) (evil-prim V1))\n"
    (bundle / "residual.kl").write_bytes(unk_res)
    cert["residual_kl_digest"] = sha256_prefixed(unk_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=False)
    if "outside RV64GC KLambda allowlist" not in out:
        raise SystemExit(f"expected allowlist rejection for evil-prim, got:\n{out}")

    # 6c. Valid residual.kl using all_prims, all_specials, binders, cond, and local defuns passes.
    rich_res = (
        b"(defun helper (V0) (trap-error (+ V0 1) (lambda E 0)))\n"
        b"(defun factor-fold (V1) "
        b"(cond ((= V1 0) (shen.f-error factor-fold)) "
        b"((and (number? V1) (> V1 0)) (let F (lambda X (helper X)) (F V1))) "
        b"(true (hd (append (cons V1 ()) ())))))\n"
    )
    (bundle / "residual.kl").write_bytes(rich_res)
    cert["residual_kl_digest"] = sha256_prefixed(rich_res)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check for rich allowlisted residual.kl, got:\n{out}")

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

    # 8b. Valid cert-v2 with advice forms passes; cert-v99 is rejected.
    write_valid_bundle(bundle)
    (bundle / "entry.kl").unlink(missing_ok=True)
    cert_v2 = (
        b"(cert-v2\n"
        b"  (datatypes (bool (true) (false)))\n"
        b"  (laws (comm-add (+ A B) (+ B A)))\n"
        b"  (target factor-fold\n"
        b"    (sim (bisim factor-fold))\n"
        b"    (egraph-rewrites (rule add-comm))\n"
        b"    (hop sc (defun factor-fold (V1) (+ (* V1 2) (* V1 3))) "
        b"(defun factor-fold (V1) (+ (* 2 V1) (* 3 V1))))))\n"
    )
    (bundle / "cert.kl").write_bytes(cert_v2)
    cert = json.loads((bundle / "certificate.json").read_text(encoding="utf-8"))
    cert["cert_kl"] = "cert.kl"
    cert["cert_kl_digest"] = sha256_prefixed(cert_v2)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check with valid cert-v2, got:\n{out}")

    cert_v99 = b"(cert-v99 (target factor-fold))\n"
    (bundle / "cert.kl").write_bytes(cert_v99)
    cert["cert_kl_digest"] = sha256_prefixed(cert_v99)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=False)
    if "cert-v1 or (cert-v2" not in out:
        raise SystemExit(f"expected cert-v99 rejection, got:\n{out}")

    # 9. Real entry.kl using `pr` (non-allowlisted) still passes because entry.kl keeps the denylist.
    write_valid_bundle(bundle)
    entry_pr = b'(defun app-main () (pr "ok" (stoutput)))\n'
    (bundle / "entry.kl").write_bytes(entry_pr)
    cert = json.loads((bundle / "certificate.json").read_text(encoding="utf-8"))
    cert["entry_kl"] = "entry.kl"
    cert["entry_kl_digest"] = sha256_prefixed(entry_pr)
    (bundle / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check with entry.kl using pr/stoutput, got:\n{out}")

    # 10. Check emitted bundles under /tmp when present.
    for maybe_dir in ("/tmp/anvil_tree_bundle", "/tmp/anvil_fut_bundle"):
        p = Path(maybe_dir)
        if p.is_dir():
            out = run_checker(p, expect_ok=True)
            if "PASS anvil-check" not in out:
                raise SystemExit(f"expected PASS anvil-check for {p}, got:\n{out}")

    # 11. Adversarial allowlist & parser tests on residual.kl.
    def set_res(data: bytes) -> None:
        (bundle / "residual.kl").write_bytes(data)
        c = json.loads((bundle / "certificate.json").read_text(encoding="utf-8"))
        c["residual_kl_digest"] = sha256_prefixed(data)
        (bundle / "certificate.json").write_text(json.dumps(c), encoding="utf-8")

    write_valid_bundle(bundle)
    (bundle / "entry.kl").unlink(missing_ok=True)
    for bad_res, expect_substr, desc in [
        (b"(defun factor-fold (V1) ] V1)\n", "Shen bracket", "bare closing bracket"),
        (b'(defun factor-fold (V1) (let F read-file (F "/etc/passwd")))\n', "excluded from RV64GC verification lane", "first-class read-file"),
        (b"(defun factor-fold (V1) (let F shen-jit.exit (F 0)))\n", "excluded from RV64GC verification lane", "first-class shen-jit.exit"),
        (b"(defun (evil-prim 1) () 0)\n", "malformed defun name", "compound defun name"),
        (b"(defun f ((evil-prim 1)) 0)\n", "malformed defun parameter", "compound defun parameter"),
        (b"(defun f (V0) (let (evil-prim 1) 0 0))\n", "malformed let binder", "compound let binder"),
        (b"(defun f (V0) (defun g (V1) V1))\n", "nested defun", "nested defun"),
    ]:
        set_res(bad_res)
        out = run_checker(bundle, expect_ok=False)
        if expect_substr not in out:
            raise SystemExit(f"expected {expect_substr!r} for {desc}, got:\n{out}")

    # (type E T) accepts non-expression type annotation T.
    set_res(b"(defun f (V0) (type V0 (list number)))\n")
    out = run_checker(bundle, expect_ok=True)
    if "PASS anvil-check" not in out:
        raise SystemExit(f"expected PASS anvil-check for (type V0 (list number)), got:\n{out}")

print("PASS tests/anvil_bundle.py")
