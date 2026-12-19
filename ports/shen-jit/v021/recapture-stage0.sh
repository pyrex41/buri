#!/usr/bin/env bash
# Run in the build-rv64.sh container. The raw inputs and outputs stay separate.
set -euo pipefail
export LC_ALL=C
lock=$(cd "$(dirname "$0")/.." && pwd)/v021.lock.json
cd "${1:-/tmp/shen-jit-v021-rv64}"
field() { python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$lock" "$1"; }
test "$(git rev-parse HEAD)" = "$(field commit)"
git diff --exit-code HEAD -- Makefile src/lowerer generated.sha256
echo "$(field binary_sha256)  build/shen-jit" | sha256sum -c -
(cd build && grep ' stage0/' ../generated.sha256 | sha256sum -c --quiet -)
make -B build/tools/lower.shen build/tools/namespaces.shen
out=$(mktemp -d "$PWD/build/recapture.XXXXXXXX")
echo "Raw observations at $out"
timeout 600 qemu-riscv64 -cpu rv64,v=false build/shen-jit script \
  src/lowerer/stage0.shen .deps/kernel/klambda/ "$out/" >"$out/run.log"
for dir in build/stage0 "$out"; do
  (cd "$dir" && sha256sum -- *.forms *.sbc) >"$out/$(basename "$dir").sha256"
done
diff -u "$out/stage0.sha256" "$out/$(basename "$out").sha256"
cat "$out"/*.sbc | wc -l
sha256sum "$out/stage0.sha256"
echo "$(field stage0_manifest_sha256)  $out/stage0.sha256" | sha256sum -c -
timeout 600 qemu-riscv64 -cpu rv64,v=false build/runtime --stage1 "$out" "$out/rebuilt.img"
cmp build/shen-jit.img "$out/rebuilt.img"
echo "$(field image_sha256)  $out/rebuilt.img" | sha256sum -c -
cat build/runtime "$out/rebuilt.img" | cmp - build/shen-jit
cat "$out/run.log"
