# Shen/JIT v0.21 RV64 lane

Run from Búri's root on a Docker host with arm64 Linux support.

```sh
id=$(docker run -d --platform linux/arm64 --cpus 3 --memory 4g \
  -v "$PWD/ports/shen-jit:/ports:ro" ubuntu:24.04 sleep 1200)
docker exec "$id" bash /ports/v021/build-rv64.sh &&
  SHEN_JIT_V021_CONTAINER="$id" ports/shen-jit/v021/test-vectors-qemu.sh
docker rm -f "$id"
```

Two clean runs at the default path produced identical executables.
The QEMU gate checks the executable and native suite against v021.lock.json
and runs with RVV disabled. The 323 upstream checks include vector operations.
An additional test isolates the high bit in each of 16 lanes. These are
empirical checks. The Docker base and apt repositories remain mutable.

This research executable uses a single RWX arena segment and explicit TLS.
It retains the legacy arena and fsqrt.d changes and adjusts the heap guard.
Scalar operations use 16 byte lanes in the frame, with an extra temporary
for aliased lookups. The build does not qualify earlier compiler witnesses,
prove emitter correctness or replace the v0.6 evidence target.

## Reproduce the stage-zero inputs and image

Before removing the build container, run
`docker exec "$id" bash /ports/v021/recapture-stage0.sh`.
This runs the pinned upstream stage-zero driver under the rebuilt RV64
executable. It compares every generated .forms and .sbc file by name and
SHA-256, rebuilds the image and compares the concatenation with the locked
binary. The script prints the scratch directory for further analysis.

Two captures observed 25 groups, 1,562 top-level definitions, 1,565 nested
code objects and 87,219 bytecode instructions. These are empirical counts.
The input is KLambda and the final image is still a runtime input. This
does not check each internal lowering pass or future native code.

Use `docker exec "$id" bash /ports/v021/trace-stage0.sh` to also record
two intermediate traces. The driver instruments a private copy of the
lowerer loaded as Shen source. Each share.trace row contains the function
name, parameters, body after type erasure and shared body. Each norm.trace
row contains the name, parameters and first normalized body. The script
checks the 1,562 rows in each file against repeated captures and requires
the final stage-zero files to match the uninstrumented run. It does not
trace retry normalization or establish that the shipped in-image lowerer
uses the same intermediate values.
