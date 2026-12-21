"""Keep v18 immutable and audit the executable checker separately."""
from pathlib import Path
import hashlib, json, os, re, sys
here = Path(__file__).resolve().parent
root = here.parent
out = root / os.environ.get("ATLAS_HOL_BUILD","hol/build")
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)
log = (out/"atlascheck-check.log").read_text()
require("PASS AtlasCheck\n" in log and not any(x in log for x in
        ("Exception-", "Static Errors", "error:")), "HOL reload failed")
proofs = {name:" ".join(t.split()) for name,t in
          re.findall(r"^BEGIN (\w+)\n(.*?)\nPASS \1$",log,re.M|re.S)}
require(len(proofs)==16,"missing proof")
lines = [x for x in (out/"atlascheck-live.log").read_text().splitlines()
         if x.startswith(("PASS ","ROWS "))]
require(lines[-7:]==["PASS f3","ROWS f3 3240","PASS f2","ROWS f2 136",
                     "PASS f1","ROWS f1 3","PASS PROJECTIONS"] and
        len(lines)==28 and "PASS CHECKER" in lines, "live test drift")
files = [f for f in here.iterdir() if f.is_file() and f.name not in ("ledger.json","README.md")]
files += [root/x for x in ("manifest/v18/ledger.json","manifest/v18/targets.json",
    "finish27/views.sml","finish27/induction.sml","finish28/check.sml","finish28/reuse","audit27/open.sml","audit27/root.sml","audit27/tail.sml",
    "audit27/prim.sml","audit27/invert.sml","audit27/rules.sml","finish28/raw.sml",
    "finish28/issue.sml","allocation/ir.shen","base/online.shen","proof/stages.shen")]
data = dict(parent="manifest/v18/ledger.json", theory="AtlasCheck", domain="allocationWF p",
    proved=proofs, runtime_tests=lines,
    limits=["Automatic history recovery is complete for specOnline output only.",
            "General specCheck equivalence existentially quantifies the history tape.",
            "Shen source to shallow equations, host primitives, parsing and JIT are outside the kernel proof."],
    sha256={str(f.relative_to(root)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(files)})
blob=json.dumps(data,indent=2,ensure_ascii=False)+"\n"
path=here/"ledger.json"
if sys.argv[1:]==["--record"]:
    path.write_text(blob)
    (here/"results/hol.txt").write_text(log[log.index("BEGIN walk_simulation"):].split("PASS AtlasCheck")[0]+"PASS AtlasCheck\n")
    (here/"results/live.txt").write_text("\n".join(lines)+"\n")
require(path.read_text()==blob,"checker ledger drift")
print("PASS AtlasCheck 16 results, 3 live projection checks")
