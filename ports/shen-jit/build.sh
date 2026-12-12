#!/bin/bash
# The named build of the Shen/JIT lane (docs/SHEN-JIT.md), at the frozen pin: static, ET_EXEC, musl, RV64GC shen-jit with a static RWX code arena.
# Run inside a fresh ubuntu:24.04 linux/arm64 container, with this directory readable:
#   docker run --rm --platform linux/arm64 -v "$PWD":/ports ubuntu:24.04 bash /ports/build.sh [OUT]
# OUT defaults to /tmp/shen-jit-rv64. The binary needs qemu-riscv64 (or RISC-V) to run.
# The hash depends on OUT, since -g records the build directory: the named binary (toolchain.lock.json)
# is built with OUT=/lps/p6/sj (JOBS=2). At 0.6 that command reproduced in buri-lps and in two fresh containers.
# The C compiler stays -mcpu=baseline_rv64. SLJIT emits the V extension only when SLJIT_CONFIG_RISCV_VECTOR
# is set; baseline_rv64 does not define __riscv_vector, so the wrapper passes -DSLJIT_CONFIG_RISCV_VECTOR=100.
# The first sljit_create_compiler then reads vlenb (CSR 0xc22). Stage 1 runs under qemu-riscv64 with no -cpu.
# If that process dies on an illegal instruction, the fault text is printed and stage 1 is run again with
# qemu-riscv64 -cpu "$STAGE1_CPU" (default max), which has V.
set -euo pipefail
SPIKE=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-/tmp/shen-jit-rv64}
COMMIT=9cde2bf541821cd09d3f0354a3f4a74f80798c62
ZIG=zig-linux-aarch64-0.13.0
ZIG_SHA256=041ac42323837eb5624068acd8b00cd5777dac4cf91179e8dad7a7e90dd0c556
STAGE1_CPU=${STAGE1_CPU:-max}

export DEBIAN_FRONTEND=noninteractive
command -v qemu-riscv64 >/dev/null && command -v git >/dev/null || {
  apt-get update -qq >/dev/null
  apt-get install -y -qq qemu-user make curl xz-utils git ca-certificates >/dev/null 2>&1
}
if [ ! -x /opt/$ZIG/zig ]; then
  curl -fsSL -o /opt/zig.tar.xz https://ziglang.org/download/0.13.0/$ZIG.tar.xz
  echo "$ZIG_SHA256  /opt/zig.tar.xz" | sha256sum -c -
  tar -C /opt -xf /opt/zig.tar.xz
fi
# A private, empty Zig cache: zig cc reuses a cached object whose debug info names the directory it was first
# compiled in, so a cache shared with another checkout changes the bytes (found at the 0.6 re-pin).
# Its path is fixed by OUT, since the objects it holds record it too.
ZC=$OUT.zig-cache; rm -rf "$ZC"
export ZIG_GLOBAL_CACHE_DIR=$ZC/g ZIG_LOCAL_CACHE_DIR=$ZC/l
CC_RV=/usr/local/bin/cc-rv64
cat > $CC_RV <<EOF
#!/bin/sh
exec /opt/$ZIG/zig cc -target riscv64-linux-musl -mcpu=baseline_rv64 -fno-sanitize=undefined -fno-pie -no-pie -DSLJIT_CONFIG_RISCV_VECTOR=100 "\$@"
EOF
chmod +x $CC_RV

rm -rf "$OUT"; git config --global --add safe.directory '*'
git clone -q https://github.com/tizoc/shen-jit.git "$OUT"; cd "$OUT"; git checkout -q $COMMIT
git apply "$SPIKE/shen-jit-rv64-arena.patch"

# Stage 0 with the pinned native host, checked against the repository's manifest.
make deps >/dev/null
make build/stage0/.done >/dev/null
( cd build && grep ' stage0/' ../generated.sha256 | sha256sum -c --quiet - )
echo "stage 0 matches generated.sha256"

$CC_RV -std=c11 -O2 -g ${SPIKE_ARENA_CFLAGS:-} -c spikes-overlay/arena.c -o spikes-overlay/arena.o
make -j"${JOBS:-$(nproc)}" build/runtime CC=$CC_RV >"$OUT.compile.log" 2>&1
(
  cd build
  set +e
  qemu-riscv64 ./runtime --stage1 stage0 shen-jit.img >"$OUT.stage1.log" 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 0 ]; then
    if [ "$rc" -eq 132 ] || grep -q -E 'Illegal instruction|illegal instruction' "$OUT.stage1.log"; then
      echo "stage 1 fault on qemu-riscv64 (default CPU), exit $rc:"
      cat "$OUT.stage1.log"
      rm -f shen-jit.img
      echo "stage 1 rerun: qemu-riscv64 -cpu $STAGE1_CPU"
      qemu-riscv64 -cpu "$STAGE1_CPU" ./runtime --stage1 stage0 shen-jit.img
    else
      echo "stage 1 failed, exit $rc:"
      cat "$OUT.stage1.log"
      exit "$rc"
    fi
  else
    echo "stage 1 completed on qemu-riscv64 (default CPU), exit 0"
    cat "$OUT.stage1.log"
  fi
  cat runtime shen-jit.img > shen-jit
  chmod +x shen-jit
  sha256sum runtime shen-jit.img shen-jit "$OUT.compile.log"
)
rm -rf "$ZC"
