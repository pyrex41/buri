#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/rocq" "$work/hol4"
cp flake.lock "$work/"
cp rocq/Arithmetic.v "$work/rocq/"
cp hol4/toolchain.lock.json "$work/hol4/"
sed 's/run k (eval e :: s)/run Halt (eval e :: s)/' hol4/buriArithmeticScript.sml > "$work/hol4/buriArithmeticScript.sml"
manifest=$PWD/migration/arithmetic.sha256
shasum -a 256 -c "$manifest"
if (cd "$work" && shasum -a 256 -c "$manifest") > "$work/result" 2>&1; then
  echo "Changed continuation escaped fingerprint check" >&2
  exit 1
fi
grep -Fxq 'hol4/buriArithmeticScript.sml: FAILED' "$work/result"
echo "Changed compiler continuation rejected by fingerprint check"
