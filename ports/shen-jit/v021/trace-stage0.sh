#!/usr/bin/env bash
# Instrument only the pinned lowerer in a private directory.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:-/tmp/shen-jit-v021-rv64}"
bash "$here/recapture-stage0.sh" "$PWD"
out=$(mktemp -d "$PWD/build/trace.XXXXXXXX")
echo "Tracing in $out"
sed -e '/^              B (defun-builder F Params Shared Sealed Kinds)$/i\
              Logged (buri.trace [F Params Body Shared])' \
    -e '/^  -> (let Body (norm Params Shared)$/a\
          Logged (buri.norm [F Params Body])' \
    build/tools/lower.shen >"$out/lower.shen"
test "$(grep -c 'Logged (buri\.' "$out/lower.shen")" = 2
sed -e "s|^(load \"build/tools/lower.shen\")$|(load \"$out/lower.shen\")|" \
    -e '/^(shen-jit.stage0.main (value \*argv\*))$/d' src/lowerer/stage0.shen >"$out/driver.shen"
cat >>"$out/driver.shen" <<SHEN
(set buri.*source* (open "$out/share.trace" out))
(set buri.*normalized* (open "$out/norm.trace" out))
(define buri.log
  S X -> (do (shen-jit.stage0.write S X) (pr (n->string 10) S)))
(define stage0.lower.buri.trace X -> (buri.log (value buri.*source*) X))
(define stage0.lower.buri.norm X -> (buri.log (value buri.*normalized*) X))
(shen-jit.stage0.main (value *argv*))
(close (value buri.*source*))
(close (value buri.*normalized*))
SHEN
timeout 600 qemu-riscv64 -cpu rv64,v=false build/shen-jit script "$out/driver.shen" .deps/kernel/klambda/ "$out/" >"$out/run.log"
(cd "$out" && sha256sum -- *.forms *.sbc >snapshot.sha256 && sha256sum *.trace)
(cd build/stage0 && sha256sum -- *.forms *.sbc) | cmp - "$out/snapshot.sha256"
n=$(cat "$out"/*.sbc | wc -l)
for file in "$out"/*.trace; do test "$(wc -l <"$file")" = "$n"; done
(cd "$out" && sha256sum -c - <<'HASHES'
1ff1f49bd4d8de1ebc7d710042326541858e7eb8ad82d59c58f896d5e9239888  norm.trace
eeb050edb5801b53585f9b711e0d0648ed12228f0c45385bb2ea1ea7749f0c70  share.trace
HASHES
)
