#!/bin/sh
# Deterministic RV64 execution gate for Shen-JIT v0.21 native bytecode.
# The upstream native corpus uses shen-jit.install-code through define-native;
# it computes and checks every result (including aliasing, masks, shifts and
# lookup). This wrapper makes the QEMU execution explicit and reproducible.
set -eu

container=${SHEN_JIT_V021_CONTAINER:-}
bin=${SHEN_JIT_V021_QEMU_BIN:-/tmp/shen-jit-v021-rv64/build/shen-jit}
tests=${SHEN_JIT_V021_QEMU_TESTS:-/tmp/shen-jit-v021-rv64/tests/native.shen}
if [ -z "$container" ]; then
  echo 'set SHEN_JIT_V021_CONTAINER to the running RV64 build container' >&2
  exit 2
fi

lock=$(dirname "$0")/../v021.lock.json
check_digest() {
  expected=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$lock" "$1")
  actual=$(docker exec "$container" sha256sum -- "$2")
  test "${actual%% *}" = "$expected" || { echo "digest mismatch for $2" >&2; exit 1; }
}
check_digest binary_sha256 "$bin"
check_digest native_test_sha256 "$tests"
output=$(docker exec "$container" timeout 120 qemu-riscv64 -cpu rv64,v=false "$bin" eval -m native -l "$tests" 2>&1)
printf '%s\n' "$output"
printf '%s\n' "$output" | grep -Fxq '323 passed, 0 failed'
echo 'SHEN_JIT_V021_QEMU_VECTOR_TESTS_OK install-code=deterministic passed=323 failed=0'
output=$(docker exec -i "$container" timeout 120 qemu-riscv64 -cpu rv64,v=false "$bin" eval -m native -l /dev/stdin <"$(dirname "$0")/mask.shen")
printf '%s\n' "$output" | grep -Fx 'BURI_MASK_OK 16'
