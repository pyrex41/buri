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

output=$(docker exec "$container" qemu-riscv64 "$bin" eval -m native -l "$tests" 2>&1)
printf '%s\n' "$output"
case "$output" in
  *'323 passed, 0 failed'*) ;;
  *) echo 'deterministic native vector corpus did not pass' >&2; exit 1 ;;
esac
echo 'SHEN_JIT_V021_QEMU_VECTOR_TESTS_OK install-code=deterministic passed=323 failed=0'
