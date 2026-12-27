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
    if "cert-v1, (cert-v2, or (cert-v3" not in out:
        raise SystemExit(f"expected cert-v99 rejection, got:\n{out}")

    # 9. Real entry.kl using `pr` (non-allowlisted) still passes because entry.kl keeps the denylist.
    write_valid_bundle(bundle)
    (bundle / "cert.kl").unlink(missing_ok=True)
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

    # 12. Pure S-expr cert-v3 bundle without certificate.json (plus tamper tests).
    v3_bundle = Path(tmp) / "v3-bundle"
    v3_bundle.mkdir(parents=True, exist_ok=True)
    v3_src = b"(define factor-fold X -> (+ (* X 2) (* X 3)))\n"
    v3_spec = b"(defun factor-fold (V0) (+ (* V0 2) (* V0 3)))\n"
    v3_res = b"(defun factor-fold (V0) (* 5 V0))\n"
    v3_entry = b'(defun app-main () (pr "ok" (stoutput)))\n'
    (v3_bundle / "spec.kl").write_bytes(v3_spec)
    (v3_bundle / "residual.kl").write_bytes(v3_res)
    (v3_bundle / "entry.kl").write_bytes(v3_entry)
    v3_src_file = Path(tmp) / "v3_src.shen"
    v3_src_file.write_bytes(v3_src)
    src_dig = sha256_prefixed(v3_src)
    spec_dig = sha256_prefixed(v3_spec)
    res_dig = sha256_prefixed(v3_res)
    entry_dig = sha256_prefixed(v3_entry)
    cert_v3 = (
        "(cert-v3\n"
        "  (meta\n"
        '    (format "anvil-buri-bundle-3")\n'
        "    (digests\n"
        f'      (source "{src_dig}")\n'
        f'      (spec "{spec_dig}")\n'
        f'      (residual "{res_dig}")\n'
        f'      (entry "{entry_dig}")))\n'
        "  (targets\n"
        "    (target factor-fold\n"
        "      (hop sc (defun factor-fold (V0) (+ (* V0 2) (* V0 3))) "
        "(defun factor-fold (V0) (* 5 V0)))))\n"
        "  (datatypes)\n"
        "  (laws)\n"
        "  (b-theory\n"
        "    (ac + *)\n"
        "    (assoc)\n"
        "    (comm)))\n"
    )
    (v3_bundle / "cert.kl").write_text(cert_v3, encoding="utf-8")
    out = run_checker(v3_bundle, "--source", v3_src_file, expect_ok=True)
    if "PASS anvil-check" not in out or "factor-fold" not in out:
        raise SystemExit(f"expected PASS anvil-check for pure cert-v3 bundle, got:\n{out}")

    # Flip one hex digit in the residual digest inside cert.kl -> must fail loudly.
    flipped_last = "0" if res_dig[-1] != "0" else "1"
    bad_res_dig = res_dig[:-1] + flipped_last
    (v3_bundle / "cert.kl").write_text(cert_v3.replace(res_dig, bad_res_dig), encoding="utf-8")
    out = run_checker(v3_bundle, expect_ok=False)
    if "residual.kl digest mismatch" not in out:
        raise SystemExit(f"expected residual.kl digest mismatch for tampered cert-v3, got:\n{out}")

    # Flip one hex digit in the source digest inside cert.kl with --source -> must fail loudly.
    flipped_src = "0" if src_dig[-1] != "0" else "1"
    bad_src_dig = src_dig[:-1] + flipped_src
    (v3_bundle / "cert.kl").write_text(cert_v3.replace(src_dig, bad_src_dig), encoding="utf-8")
    out = run_checker(v3_bundle, "--source", v3_src_file, expect_ok=False)
    if "source digest mismatch" not in out:
        raise SystemExit(f"expected source digest mismatch for tampered cert-v3, got:\n{out}")

    # Flip one hex digit in the entry digest inside cert.kl -> must fail loudly.
    flipped_ent = "0" if entry_dig[-1] != "0" else "1"
    bad_ent_dig = entry_dig[:-1] + flipped_ent
    (v3_bundle / "cert.kl").write_text(cert_v3.replace(entry_dig, bad_ent_dig), encoding="utf-8")
    out = run_checker(v3_bundle, expect_ok=False)
    if "entry.kl digest mismatch" not in out:
        raise SystemExit(f"expected entry.kl digest mismatch for tampered cert-v3, got:\n{out}")

    # Bracket inside cert-v3 is rejected.
    (v3_bundle / "cert.kl").write_text(cert_v3.replace("(ac + *)", "(ac [+ *])"), encoding="utf-8")
    out = run_checker(v3_bundle, expect_ok=False)
    if "Shen bracket" not in out:
        raise SystemExit(f"expected Shen bracket rejection in cert-v3, got:\n{out}")

    # Malformed cert-v3 without (meta ...) is rejected.
    (v3_bundle / "cert.kl").write_text("(cert-v3 (targets (target factor-fold)))\n", encoding="utf-8")
    out = run_checker(v3_bundle, expect_ok=False)
    if "missing required (meta" not in out:
        raise SystemExit(f"expected missing meta rejection in cert-v3, got:\n{out}")

    # Wrong cert-v3 format string is rejected.
    (v3_bundle / "cert.kl").write_text(
        cert_v3.replace("anvil-buri-bundle-3", "anvil-buri-bundle-99"), encoding="utf-8"
    )
    out = run_checker(v3_bundle, expect_ok=False)
    if "unsupported cert-v3 format" not in out:
        raise SystemExit(f"expected unsupported cert-v3 format rejection, got:\n{out}")

    # Allowlist check still runs on residual.kl for cert-v3 bundles.
    evil_res = b"(defun factor-fold (V0) (evil-prim V0))\n"
    evil_dig = sha256_prefixed(evil_res)
    (v3_bundle / "residual.kl").write_bytes(evil_res)
    (v3_bundle / "cert.kl").write_text(cert_v3.replace(res_dig, evil_dig), encoding="utf-8")
    out = run_checker(v3_bundle, expect_ok=False)
    if "outside RV64GC KLambda allowlist" not in out:
        raise SystemExit(f"expected allowlist rejection on cert-v3 residual.kl, got:\n{out}")

print("PASS tests/anvil_bundle.py")
