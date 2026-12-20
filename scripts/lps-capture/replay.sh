#!/usr/bin/env bash
set -euo pipefail
test "$#" = 3 || { echo 'usage: replay.sh BURI_ROOT PREPARED_LPS NEW_OUTPUT' >&2; exit 2; }
tools=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
lps=$(cd "$2" && pwd)
mkdir "$3"
cd "$3"
export OCAMLRUNPARAM=d=4
ulimit -v 4100000
rocq --version | tee versions.log
grep -F 'version 9.3.0' versions.log
dune --version >>versions.log
(cd "$lps"; sha256sum -c "$tools/inputs.sha256") >inputs.log
mkdir tree
cut -c67- "$tools/inputs.sha256" | tar -C "$lps" -chf - -T - | tar -C tree -xf -
(cd tree; sha256sum -c "$tools/inputs.sha256") >>inputs.log
targets=()
while read -r src rel digest rest; do
  mkdir -p "$(dirname "$src")" "tree/theories/Examples/${rel%/*}"
  cp "$repo/$src" "$src"
  echo "$digest  $src" | sha256sum -c -
  cp "$src" "tree/theories/Examples/$rel"
  targets+=("theories/Examples/${rel}o")
done <"$tools/targets.tsv"
test "${#targets[@]}" = 41
(cd tree; timeout 690 dune build -j2 "${targets[@]}") >build.log 2>&1
ulimit -f 32768
B=tree/_build/default/theories
while read -r src rel digest glob obj req raw; do
 base=$B/Examples/${rel%.v}
 cmp "$base.v" "$src"
 mod=$(sed -n '2s/^F//p' "$base.glob")
 test "$mod" = "LinuxProcessSemantics.Examples.$(echo "${rel%.v}" | tr / .)"
 dir=queries/$mod
 mkdir -p "$dir"
 {
 echo "Require $mod."
 echo 'Set Printing All.'
 echo "Print Module $mod."
 awk -v m="$mod" '/^(prf|def|ax|scheme) / {k=m"."($3=="<>"?"":$3".")$4; print "Check "k".";print "Print Assumptions "k"."; if($1=="prf")print "Print All Dependencies "k"."}' "$base.glob"
 } >"$dir/Inspect.v"
 echo "$req  $dir/Inspect.v" | sha256sum -c -
 timeout 45 rocq compile -Q "$B" LinuxProcessSemantics "$dir/Inspect.v" >"$dir/raw.log" 2>&1
 sha256sum "$base.glob" "$src" "$base.vo" "$dir/Inspect.v" "$dir/raw.log" >"$dir/SHA256SUMS"
done <"$tools/targets.tsv"
python3 "$tools/index.py" . >lps-930.jsonl
