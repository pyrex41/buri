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
