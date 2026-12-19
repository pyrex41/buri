#!/bin/sh
# Functional v0.21 host-lane coverage for all byte-vector primitives.
# This is runtime evidence. It does not establish compiler correctness.
set -eu

src=${SHEN_JIT_V021_SRC:-}
bin=${SHEN_JIT_V021_BIN:-}
if [ -z "$src" ]; then
  src=$(mktemp -d "${TMPDIR:-/tmp}/buri-shen-jit-v021-tests.XXXXXX")
  trap 'rm -rf "$src"' EXIT HUP INT TERM
  git clone --quiet --branch v0.21 --depth 1 https://github.com/tizoc/shen-jit.git "$src"
fi
expected=264d552e81bbd81e7005620435379cd84c62cadd
test "$(git -C "$src" rev-parse HEAD)" = "$expected"
test -z "$(git -C "$src" status --porcelain)"

if [ -z "$bin" ]; then
  make -C "$src" deps >/dev/null
  make -C "$src" -j2 build/shen-jit >/dev/null
  bin=$src/build/shen-jit
fi
test -x "$bin"
version=$($bin --version)
case "$version" in
  '43.9 '*'implementation ("shen-jit" "0.21")'*) ;;
  *) echo "unexpected Shen/JIT v0.21 version: $version" >&2; exit 2 ;;
esac

# The upstream native test exercises the implementation through the public
# compiler/checker path. Its low-level primitive names are split between the
# executable test and the deterministic fuzz corpus, so check both before
# running it. This prevents a future upstream edit from silently removing a
# primitive from this gate.
ops='vec-load vec-store vec-splat vec-move vec= vec-and vec-or vec-xor vec-max vec-min vec+ vec- vec-andnot vec-shr vec-lookup vec-mask'
for op in $ops; do
  rg -q --fixed-strings -- "$op" "$src/tests/native.shen" "$src/tests/native_fuzz.py" || {
    echo "missing vector operation in native corpus: $op" >&2
    exit 3
  }
done
count=$(printf '%s\n' "$ops" | wc -w | tr -d ' ')
test "$count" = 16

# Invoke the test runner directly instead of relying on the historical Make
# pipeline, whose awk status check rejects the valid comma in "N passed, 0
# failed" on some awk implementations.
output=$("$bin" eval -m native -l "$src/tests/native.shen" 2>&1)
printf '%s\n' "$output"
printf '%s\n' "$output" | rg -q '^[0-9]+ passed, 0 failed$'

# Direct arithmetic smoke keeps this gate sensitive to a dead or unusable
# executable even when test-native changes its reporting format.
result=$(printf '(+ 2 3)\n' | "$bin" repl)
printf '%s\n' "$result" | rg -q '^\(0[-+]\) 5[[:space:]]*$'
echo "SHEN_JIT_V021_VECTOR_TESTS_OK operations=$count version=$version"
