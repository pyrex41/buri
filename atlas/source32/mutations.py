"""Compare the same HOL compiler with a fresh JIT on edited source blocks."""
from pathlib import Path
import os
import re
import subprocess

root = Path(__file__).resolve().parents[1]
os.chdir(root)
out = Path(os.environ.get("ATLAS_HOL_BUILD", "hol/build")).resolve()
src = Path("check32/check.shen").read_text()
kl = Path("replay32/checker.kl").read_bytes()
prelude = ["base/syntax", "base/emit", "base/stages", "proof/stages",
           "base/online", "allocation/ir"]
jit = str(Path(os.environ["JIT_ROOT"]).resolve() / "build/shen-jit")
names = "[cc.pattern cc.pats cc.key cc.history cc.path cc.edges cc.cover cc.rows cc.distinct cc.verify]"
cases = {
    "alpha": ("let Keys (map (fn hd) Ws)\n      (and (cc.distinct Keys)\n"
              "           (cc.rows P [main [[q S] hole]] Keys",
              "let List (map (fn hd) Ws)\n      (and (cc.distinct List)\n"
              "           (cc.rows P [main [[q S] hole]] List"),
    "catch": ("(/. Err false)", "(/. Err true )"),
    "scope": ("(element? K Keys)", "(element? K Tail)"),
    "unbound": ("(element? K Keys)", "(element? K Lost)"),
}
for tag, (old, new) in cases.items():
    if src[437:1728].count(old) != 1 or len(old) != len(new):
        raise ValueError(tag)
    path = out / (tag + ".shen")
    path.write_text(src[:437] + src[437:1728].replace(old, new) + src[1728:])
    if tag == "unbound":
        continue
    target = out / (tag + ".kl")
    target.unlink(missing_ok=True)
    subprocess.run([jit, "eval", *[a for x in prelude for a in ("-l", x+".shen")],
                    "-l", str(path), "-e", "(set *maximum-print-sequence-size* 10000)",
                    "-e", f'(write-to-file "{target}" (make-string "~R~%" (map (/. X (ps X)) {names})))'],
                   stdout=subprocess.DEVNULL, check=True)
    if (target.read_bytes() == kl) != (tag == "alpha"):
        raise ValueError("unexpected capture " + tag)
# This edit creates an extra factorization temporary. Subsequent generated
# binders advance by one. Undo only that specific, injective token renaming.
raw = (out / "scope.kl").read_text()
old_names = {f"V{i}" for i in [*range(2180, 2187), *range(2194, 2200)]}
old_names.update(["W2200", "Z2201", "Z2202"])
inverse = {x[0] + str(int(x[1:]) + 1): x for x in old_names}
parts = re.split(r"([()\s])", raw)
if not set(inverse) <= set(parts) or (old_names - inverse.keys()) & set(parts):
    raise ValueError("scope binder schedule drift")
(out / "scope-renamed.kl").write_text("".join(inverse.get(x, x) for x in parts))
with (out / "source-mutations.log").open("w") as log:
    subprocess.run(["hol"], cwd=out, stdout=log, stderr=subprocess.STDOUT,
                   input=Path("source32/mutations.sml").read_bytes(), check=True)
lines = (out / "source-mutations.log").read_text().splitlines()
for tag in cases:
    if "PASS " + tag not in lines:
        raise ValueError(tag + " failed, see source-mutations.log")
    print("PASS", tag)
