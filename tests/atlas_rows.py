"""A4 live correspondence and byte mutation regressions."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
A = ROOT / "atlas"
JIT = Path(os.environ.get("JIT_ROOT", ROOT / "_build/jit26-v021")).resolve() / "build/shen-jit"
SOURCES = ("base/syntax", "base/emit", "base/stages", "proof/stages", "base/online",
           "allocation/ir", "check32/check", "data", "integration/rows")


def check(bundle, accepted):
    (bundle / "out").mkdir(exist_ok=True)
    cmd = [str(JIT), "eval"]
    cmd.extend(x for source in SOURCES for x in ("-l", str(A / (source + ".shen"))))
    cmd.extend(("-e", '(atlas.a4-assert ".")'))
    p = subprocess.run(cmd, cwd=bundle, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=120)
    if accepted:
        assert p.returncode == 0, p.stdout[-1200:]
        assert "ATLAS_A4_OK" in p.stdout
    else:
        assert "ATLAS_A4_OK" not in p.stdout and "Atlas A4 correspondence rejected" in p.stdout, p.stdout[-1200:]


def main():
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        for name in ("expression", "helpers", "affine"):
            bundle = root / name
            subprocess.run(("python3", str(ROOT / "scripts/atlas"), "generate",
                            str(A / "examples" / (name + ".atlas")), str(bundle)),
                           check=True, timeout=150)
            check(bundle, True)
            cert = bundle / "program.cert"
            kl = bundle / "program.kl"
            proof = bundle / "program.proof"
            tape = bundle / "program.tape"
            ir = bundle / "program.ir"
            originals = {p: p.read_text() for p in (cert, kl, proof, tape, ir)}
            cases = [(proof, originals[proof].replace("lookup", "bogus", 1)),
                     (tape, originals[tape].replace("main", "unknown", 1)),
                     (ir, originals[ir].replace("(+ ", "(* ", 1))]
            cases.append((cert, re.sub(r"\(\(([^ ()]+) ", r"((atlas.renamed ", originals[cert], count=1)))
            cases.append((cert, originals[cert].replace("(main (", "(alternate (", 1)))
            cases.append((kl, re.sub(r"(\(defun [^ ]+ \()([^ )]+)", r"\1renamed", originals[kl], count=1)))
            edges = re.sub(r"(\) \()atlas\.main\d+", r"\1atlas.main3", originals[cert], count=1)
            if edges != originals[cert]:
                cases.append((cert, edges))
            call = re.sub(r"(\) \()atlas\.main\d+", r"\1atlas.main3", originals[kl], count=1)
            if call != originals[kl]:
                cases.append((kl, call))
            static = re.sub(r"\d+", "987654", originals[cert], count=1)
            cases.append((cert, static))
            for index, (path, changed) in enumerate(cases):
                assert changed != originals[path], (path, name, index)
                path.write_text(changed)
                check(bundle, False)
                path.write_text(originals[path])
            print("PASS A4", name, "entry, unique keys, parameters and available edge/call mutations rejected")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Tests require assertions")
    main()
