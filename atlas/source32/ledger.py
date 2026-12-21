"""Add the checker-specific frontend facts without changing the frozen targets."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
root = here.parent
out = root / os.environ.get("ATLAS_HOL_BUILD", "hol/build")
record = sys.argv[1:] == ["--record"]


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def results(filename, theory, count):
    log = (out / filename).read_text()
    end = f"PASS {theory}\n"
    require(end in log and not any(x in log for x in
            ("Exception-", "Static Errors", "error:")), filename)
    section = log[log.index("BEGIN "):].split(end)[0] + end
    proofs = {k: " ".join(v.split()) for k, v in
              re.findall(r"^BEGIN (\w+)\n(.*?)\nPASS \1$", section, re.M | re.S)}
    require(len(proofs) == count, theory)
    return proofs, section


def evidence(name, data):
    dest = here / "results" / name
    if record:
        dest.write_bytes(data)
    require(dest.read_bytes() == data, name)


parent = json.loads((root / "native32/ledger.json").read_text())
for path, expected in parent["sha256"].items():
    require(digest(root / path) == expected, path)
src = (root / "check32/check.shen").read_bytes()
require(src == (out / "check.shen").read_bytes(), "source changed")
start = src.index(b"(define cc.pattern")
stop = src.index(b"\\\\ Extract")
require((start, stop) == (437, 1728) and src[start:stop].count(b"(define ") == 10,
        "review checker span")
captures = {}
for name in ["observed", "registered", "stock", "installed", "lowered"]:
    path = out / (name + ".kl")
    captures[name] = digest(path)
    if name in ("observed", "registered", "stock"):
        require(captures[name] == digest(root / "replay32/checker.kl"), name)
    else:
        evidence(path.name, path.read_bytes())
    if name in ("observed", "installed"):
        require(digest(out / (name + ".echo")) == digest(path), name + " round trip")
require(digest(out / "checker.kl") == captures["stock"], "pinned KL drift")
tests = {}
for name in ["stock", "observed", "installed"]:
    lines = (out / ("source-" + name + ".log")).read_text().splitlines()
    tests[name] = [line for line in lines if line.startswith(("PASS ", "ROWS "))]
    require({"PASS disconnected-auto", "PASS disconnected-explicit", "PASS CHECKER",
             "ROWS f3 3240", "ROWS f2 136", "ROWS f1 3", "PASS PROJECTIONS"}
            <= set(tests[name]) and tests[name] == tests["stock"], name)
mutations = (out / "source-mutations.log").read_text().splitlines()
require([s for s in mutations if s.startswith("PASS ")] ==
        ["PASS alpha", "PASS catch", "PASS scope", "PASS unbound"], "mutations")
tests["mutations"] = ["alpha", "catch", "scope with explicit binder shift", "unbound"]
proofs, text = results("source-check.log", "AtlasSource", 14)
linked, extra = results("source-link-check.log", "AtlasSourceLink", 5)
proofs.update(linked)
evidence("hol.txt", (text + extra).encode())
files = [p for p in here.iterdir() if p.is_file() and p.name not in ("ledger.json", "README.md")]
files += [root / f for f in ("native32/ledger.json", "replay32/native.sml",
         "replay32/checker.kl", "check32/check.shen", "check32/live", "check32/tests.shen",
         "check32/projections.shen", "buri32/build", "buri32/upstream.sha256")]
data = dict(parent="native32/ledger.json", upstream=parent["upstream"],
            boundary="check32/check.shen bytes [437,1728), ten verifier definitions",
            method="fixed-instance translation validation against Shen JIT 0.21",
            proved=proofs, runtime_tests=tests, capture_sha256=captures,
            requirements=parent["requirements"],
            discharged=["The HOL fragment compiler derives all ten pre-factorization bodies",
                        "The observed translation, both ps captures and pinned bytes agree",
                        "Búri parses the matching definitions with resolved lexical bindings",
                        "Búri definition installation and execution correspondence"],
            remaining=["Observer, serialization and running compiler binary are empirical inputs",
                       "The optimized helper bodies still require semantic validation",
                       "A universal verification of shen.shen->kl-h is outside this instance"]
                       + parent["remaining"][1:],
            sha256={str(p.relative_to(root)): digest(p) for p in sorted(files)})
blob = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
target = here / "ledger.json"
if record:
    target.write_text(blob)
require(target.read_text() == blob, "source ledger drift")
print(f"PASS {len(proofs)} source results, five captures, three projection suites")
