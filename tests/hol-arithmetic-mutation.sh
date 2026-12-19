#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/rocq" "$work/hol4"
cp flake.lock "$work/"
cp rocq/Arithmetic.v "$work/rocq/"
cp hol4/buriTerm.sml "$work/hol4/"
cp hol4/toolchain.lock.json "$work/hol4/"
sed -e 's/!x y. nadd x y = x + y/!z y. nadd z y = z + y/' -e 's/run k (eval e :: s)/run Halt (eval e :: s)/' hol4/buriArithmeticScript.sml > "$work/hol4/buriArithmeticScript.sml"
manifest=$PWD/migration/arithmetic.sha256
shasum -a 256 -c "$manifest"
if (cd "$work" && shasum -a 256 -c "$manifest") > "$work/result" 2>&1; then
  echo "Changed continuation escaped fingerprint check" >&2
  exit 1
fi
grep -Fxq 'hol4/buriArithmeticScript.sml: FAILED' "$work/result"
echo "Changed compiler continuation rejected by fingerprint check"
# An edited statement can still be well typed. Check the actual typed tree,
# including a control where only a bound variable changes spelling.
root=$PWD
(cd "$work/hol4" && "$root/scripts/hol4")
python3 - "$work/hol4/buriArithmetic.terms" <<'PY'
import hashlib, json, sys
from pathlib import Path
pins = json.loads(Path('migration/terms.json').read_text())
rows = dict(line.split(b'\t',1) for line in Path(sys.argv[1]).read_bytes().splitlines())
drift = [key.decode() for key, term in rows.items() if pins[key.decode()] != hashlib.sha256(term).hexdigest()]
if drift != ['Arithmetic.compiler_continuation']:
    sys.exit('unexpected term digest result: ' + str(drift))
print('Only the changed continuation differs after HOL typechecking')
PY
