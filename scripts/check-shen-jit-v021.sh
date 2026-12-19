#!/bin/sh
# Verify a Shen/JIT v0.21 source checkout and smoke-run its host binary.
# This is qualification evidence only. It never accepts a theorem or certificate.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
lock=$root/ports/shen-jit/v021.lock.json
src=${SHEN_JIT_V021_SRC:-}
if [ -z "$src" ]; then
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/buri-shen-jit-v021.XXXXXX")
  trap 'rm -rf "$tmp"' EXIT HUP INT TERM
  git clone --quiet --branch v0.21 --depth 1 https://github.com/tizoc/shen-jit.git "$tmp/src"
  src=$tmp/src
fi
python3 - "$lock" "$src" <<'PY'
import json, pathlib, subprocess, sys
lock = json.loads(pathlib.Path(sys.argv[1]).read_text())
src = sys.argv[2]
expected = lock["commit"]
actual = subprocess.check_output(["git", "-C", src, "rev-parse", "v0.21^{}"], text=True).strip()
head = subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip()
dirty = subprocess.check_output(["git", "-C", src, "status", "--porcelain"], text=True)
if head != expected or actual != expected:
    print(f"SHEN_JIT_V021_SOURCE_MISMATCH expected={expected} actual={head}", file=sys.stderr)
    raise SystemExit(3)
if dirty:
    print("SHEN_JIT_V021_SOURCE_DIRTY", file=sys.stderr)
    raise SystemExit(4)
print(f"shen-jit v0.21 clean source verified at {head}")
PY
bin=${SHEN_JIT_V021_BIN:-$src/build/shen-jit}
if [ -z "${SHEN_JIT_V021_BIN:-}" ]; then
  make -C "$src" deps >/dev/null
  make -C "$src" -j2 build/shen-jit >/dev/null
fi
[ -x "$bin" ] || { echo "SHEN_JIT_V021_BIN is not executable: $bin" >&2; exit 5; }
version=$("$bin" --version)
case "$version" in
  '43.9 '*'implementation ("shen-jit" "0.21")'*) ;;
  *) echo "SHEN_JIT_V021_VERSION_MISMATCH $version" >&2; exit 6;;
esac
result=$(printf '(+ 2 3)\n' | "$bin" repl)
printf '%s\n' "$result" | grep -Ex '\(0[-+]\) 5[[:space:]]*' >/dev/null || {
  echo "SHEN_JIT_V021_EVAL_FAILED" >&2
  exit 7
}
echo "shen-jit v0.21 host smoke passed: $version"
