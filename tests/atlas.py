"""Import integrity and executable regressions. No theorem decisions here."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
A = ROOT / "atlas"
jit = Path(os.environ.get("JIT_ROOT", ROOT / "_build/jit26-v021")).resolve() / "build/shen-jit"


def run(*args, reject=None, **kwargs):
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=150, **kwargs)
    if reject is None:
        if p.returncode:
            raise RuntimeError(p.stdout[-1200:])
    elif not p.returncode or reject not in p.stdout:
        raise RuntimeError(f"expected rejection {reject!r}, got {p.stdout[-500:]}")
    return p.stdout


def archive():
    assert hashlib.sha256((A / "SHA256SUMS").read_bytes()).hexdigest() == (
        "16fe71bd341e94ddd11aea244c897d5c59df2ce84b64e516732080f91e54ad02")
    assert hashlib.sha256((A / "integration/omitted").read_bytes()).hexdigest() == (
        "897aec79d6fed568c9e8b3848917b676a84b1e9a52b13ee724c9923048ccb8ae")
    missing = set((A / "integration/omitted").read_text().splitlines())
    assert len(missing) == 37
    for line in (A / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = A / name
        if name in missing:
            missing.remove(name)
            continue
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
    assert not missing
    print("PASS Atlas archive integrity")


def examples(work):
    driver = ROOT / "scripts/atlas"
    for name, a, b in (("expression", 3, 2), ("helpers", 7, 9), ("affine", 3, 2)):
        spec = A / "examples" / (name + ".atlas")
        bundle = work / name
        run(driver, "generate", spec, bundle)
        run(driver, "check", spec, bundle)
        receipt = json.loads((bundle / "manifest.json").read_text())
        assert receipt["hol4"] == receipt["native"] == "UNKNOWN"
        for x in (-7, 0, 5):
            out = run(jit, "eval", "-l", bundle / "program.shen", "-e",
                      f'(output "RESULT ~A~%" (atlas.main {x}))', cwd=work)
            assert f"RESULT {a*x+b}" in out.splitlines(), out[-400:]
        print("PASS generated", name)
    run(driver, "generate", spec, bundle, reject="Output already exists")
    for path in bundle.iterdir():
        original = path.read_bytes()
        path.write_bytes(original + b" ")
        run(driver, "check", spec, bundle, reject="bundle mismatch in " + path.name)
        path.write_bytes(original)
    extra = bundle / "extra"
    extra.touch()
    run(driver, "check", spec, bundle, reject="file set mismatch")
    extra.unlink()
    bad = work / "bad.atlas"
    for text in ("(", "(((main (x) x)) (1 2))", "(eval-kl [bogus])", spec.read_text() * 2):
        bad.write_text(text)
        run(driver, "generate", bad, work / "rejected", reject="generation failed")
        assert not (work / "rejected").exists()
    print("PASS changed artifacts and invalid inputs rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Atlas tests require Python assertions")
    archive()
    with tempfile.TemporaryDirectory() as tmp:
        run("python3", "-B", A / "manifest/v18/check.py", env=dict(os.environ, ATLAS_HOL_BUILD=tmp))
        if not args.archive_only:
            examples(Path(tmp))
