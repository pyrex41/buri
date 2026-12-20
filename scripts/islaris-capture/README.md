# Historical Islaris object and declaration capture

Run from the repository root with Python 3.10+ and Docker supporting
linux/amd64. The local image ID and Coq 8.19.0 environment are pinned in
capture.py. Both builds and all query containers run without networking.
Allow 7 GiB per container, up to two concurrent query containers.
The image ID identifies a local Docker image and is not a registry URL.

```sh
mkdir -p _build
python3 -B scripts/islaris-capture/capture.py --parent _build > _build/islaris.candidate
```

The command prints a fresh retained staging directory to stderr. Set WORK
to that path to repeat the binding offline without Docker or recompilation.

```sh
python3 -B scripts/islaris-capture/capture.py --rebind "$WORK" > _build/islaris.rebound
cmp _build/islaris.candidate _build/islaris.rebound
```

The compiler commands come from ports/arm/islaris/check-islaris-shen.sh.
Each trace variant has separate source copies, objects and build.log.
The shared arm_queries.py helper mounts each variant read-only for module
inspection. It checks qualified declarations, prints assumptions and
requests all dependencies of proofs. Keep the queries directory for the
requests, raw logs, stderr and per-module SHA256SUMS.

The binding verifies the repository and staged sources against
migration/sources.json, the logical module names, the query manifests and
the eight shared object and glob hashes in migration/arm-819.jsonl.
The output adds two default instruction modules, both default examples
and ten alternate instruction modules. All 21 qualified names recur
across variants. Keep each variant and object hash with its evidence.
Matching query hashes alone cannot distinguish these inputs.

This records object and query observations only. It makes no coqchk,
mutation, proof transfer or runtime qualification claim.
