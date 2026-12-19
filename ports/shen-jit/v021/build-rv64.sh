#!/bin/bash
# Reproducible Shen/JIT v0.21 RV64GC build. Run in ubuntu:24.04 linux/arm64.
# Usage: docker run --rm --platform linux/arm64 -v "$PWD":/ports ubuntu:24.04 \
#   bash /ports/ports/shen-jit/v021/build-rv64.sh /tmp/shen-jit-rv64
set -euo pipefail
SPIKE=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-/tmp/shen-jit-v021-rv64}
COMMIT=264d552e81bbd81e7005620435379cd84c62cadd
ZIG=zig-linux-aarch64-0.13.0
ZIG_SHA256=041ac42323837eb5624068acd8b00cd5777dac4cf91179e8dad7a7e90dd0c556
export DEBIAN_FRONTEND=noninteractive
[ ! -e "$OUT" ] || { echo "refusing existing output: $OUT" >&2; exit 2; }
if ! (for tool in qemu-riscv64 git make curl xz readelf file python3; do command -v "$tool" >/dev/null || exit 1; done); then
  apt-get update -qq >/dev/null
  apt-get install -y -qq qemu-user make curl xz-utils git ca-certificates binutils python3 file >/dev/null 2>&1
fi
if [ ! -x "/opt/$ZIG/zig" ]; then
  curl --connect-timeout 15 --max-time 180 --retry 2 -fsSL -o /opt/zig.tar.xz "https://ziglang.org/download/0.13.0/$ZIG.tar.xz"
  echo "$ZIG_SHA256  /opt/zig.tar.xz" | sha256sum -c -
  tar -C /opt -xf /opt/zig.tar.xz
fi
export ZIG_GLOBAL_CACHE_DIR="$OUT.zig-cache/g" ZIG_LOCAL_CACHE_DIR="$OUT.zig-cache/l"
cat > /usr/local/bin/cc-rv64 <<EOF
#!/bin/sh
exec /opt/$ZIG/zig cc -target riscv64-linux-musl -mcpu=baseline_rv64 -fno-sanitize=undefined -fno-pie -no-pie "\$@"
EOF
chmod +x /usr/local/bin/cc-rv64
git clone -q https://github.com/tizoc/shen-jit.git "$OUT"
cd "$OUT"
git checkout -q "$COMMIT"
[ "$(git rev-parse HEAD)" = "$COMMIT" ]
[ -z "$(git status --porcelain)" ]
PATCH="$SPIKE/../shen-jit-rv64-arena.patch"
git apply --check --include=local.mk --include='spikes-overlay/*' --include=src/runtime/jit.c "$PATCH"
git apply --include=local.mk --include='spikes-overlay/*' --include=src/runtime/jit.c "$PATCH"
python3 - <<'PY'
from pathlib import Path
p = Path('src/runtime/heap.c')
s = p.read_text()
old = '#ifdef MADV_HUGEPAGE\n'
new = '#if defined(MADV_HUGEPAGE) && !defined(SPIKE_NO_THP)\n'
if s.count(old) != 1:
    raise SystemExit(f'expected one MADV_HUGEPAGE guard, found {s.count(old)}')
p.write_text(s.replace(old, new))
PY
git apply "$SPIKE/scalar.patch"
git apply "$SPIKE/tls.patch"
cp "$SPIKE/scalar-vector.h" src/runtime/
make deps >/dev/null
make build/stage0/.done >/dev/null
( cd build && grep ' stage0/' ../generated.sha256 | sha256sum -c --quiet - )
CC_RV=/usr/local/bin/cc-rv64
"$CC_RV" -std=c11 -O2 -g -c spikes-overlay/arena.c -o spikes-overlay/arena.o
make -j"${JOBS:-2}" build/runtime CC="$CC_RV" >/dev/null
cd build
qemu-riscv64 ./runtime --stage1 stage0 shen-jit.img
cat runtime shen-jit.img > shen-jit
chmod +x shen-jit
qemu-riscv64 ./shen-jit --version
readelf -h ./shen-jit | grep -E 'Machine:.*RISC-V' >/dev/null
readelf -l ./shen-jit >program-headers
if grep -Eq 'INTERP|DYNAMIC' program-headers; then
  echo "expected static executable" >&2
  exit 1
fi
readelf -h ./shen-jit | grep -E 'Type:.*EXEC' >/dev/null
sha256sum runtime shen-jit.img shen-jit
