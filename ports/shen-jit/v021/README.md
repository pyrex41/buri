# Shen/JIT v0.21 RV64 lane

`build-rv64.sh` is the bounded arm64-container attempt for a static RV64GC
build at commit `264d552e81bbd81e7005620435379cd84c62cadd`. It verifies a clean
checkout before compiling, requires the arena patch to apply cleanly, checks
stage0 hashes, and runs the result under `qemu-riscv64`.

The script adapts the heap guard to v0.21 and applies the arena files plus the
RISC-V `fsqrt.d` emitter from the legacy patch. The arm64-container attempt
successfully compiled the arena object and reached `src/runtime/jit.c`, then
stopped on three upstream vector gaps: bytewise vector operations, vector
shift, and vector lookup. No binary hash or QEMU result is claimed until those
v0.21 operations have a reviewed RISC-V implementation.
