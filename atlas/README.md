# Forge Atlas

See [the target 27 proof audit](audit27/README.md) for the checked reduction to 13 open obligations. Run `./audit27/run` after building F14.
Start with [F14](PACKAGE-F14.md) and the [v14 ledger](manifest/v14/targets.json). Run `./verify-f14` for archived checks, `./public-live` for Shen frontend comparisons, or `./package-f14-check` for the HOL chain.

Read [Execution inversion](INVERSION.md) for the completed Package D proofs and [v4 manifest](manifest/v4/targets.json). Run ./verify-inversion for archived checks.

Read [PACKAGES-AC.md](PACKAGES-AC.md) for executable synthesis, arbitrary argument reconstruction and the [version 2 targets](manifest/v2/targets.json). Run ./verify-ac for archived checks.

Start with [PACKAGE-B.md](PACKAGE-B.md) for the mutually recursive contract theorem and the [32 frozen targets](manifest/targets.json).

Read [CONTRACTS.md](CONTRACTS.md) for Shen contracts, ANVIL and THORN replay, and HOL4 issuance through nested captures. [COVERAGE.md](COVERAGE.md) lists the proof dependencies for unrestricted coverage.

Start with [SHAPE.md](SHAPE.md) for the cert6 impossibility theorem, the unbounded restricted issuance proof, and the first Shen/THORN to HOL4 proof replay. Run `./verify-shape` to replay archived artifacts.

See [EFFECTS.md](EFFECTS.md) for the cert5 counterexample, cert6 pruning proof and embedded worklist. Run `./verify-effects` to replay the artifacts or `./effects-check` for the combined build.

See [GRAPH.md](GRAPH.md) for the counterexamples to universal cert4 issuance, the checked cert5 extension, driver execution and recursive generalization tests. Run `./verify-graph` for independent replay or `./graph-check` for the combined build.

Start with [FUNDAMENTAL.md](FUNDAMENTAL.md) for Atlas v4. Run `./verify-v4` for independent replay, `./v4-live` for all projections and `./v4-check` for the combined build.

Start with [ALLOCATION.md](ALLOCATION.md) for Atlas v3, the self-applicable allocation IR, logical relation and reconstruction proofs. Run `./verify-allocation` for archived replay, `./allocation-live` for regeneration or `./allocation-check` for the combined build.

Start with [SHIELD.md](SHIELD.md) for the nested capture fix, optimization proofs and limits of automatic certification. Run `./shield-check` for the combined build.

Start with [TOTALITY.md](TOTALITY.md) for the universal productivity theorem, frontier bound, escaping closures and the checked counterexample. Run `./total-check` for the combined build.

Start with [WITNESS.md](WITNESS.md) for the current proof-producing driver, heap bijection and theorem boundaries. Run `./verify-witness` for archived replay or `./proof-live` to regenerate the projections. The earlier release below remains a separate regression baseline.

See [RETIMING.md](RETIMING.md) for unequal-depth heap proofs, source-derived certificates and the closed-site counterexample. Run ./time-check.

See [CLOSURES.md](CLOSURES.md) for higher-order symbolic rows, exact closure identity and the [5,056-row theorem index](results/rows.tsv). Run ./row-live and ./row-check.

See [PRODUCTIVITY.md](PRODUCTIVITY.md) for the size-free embedding theorem, 41 helper proofs and syntax-derived heap equivalence. Run ./productivity-check.

See [ONLINE.md](ONLINE.md) for uncapped specialization, proof obligations and the recursive regression. Run ./online-test and ./online-check.

Start with [SHARING.md](SHARING.md) for the closure fix, checked optimization theorem, exact limits and replay. Run ./universal-check.

Start with [PIPELINE.md](PIPELINE.md) and ./stage-check for the HOL4 execution proofs from F3 through F2 to all 21 F1 members, including the generated files.

Run ./clock-check to replay every Atlas equation against the HOL4 heap machine. [CLOCK.md](CLOCK.md) explains the 4,395 proofs, callback assumptions and inlining regressions.

See [HEAP.md](HEAP.md) and ./heap-check for the general closure heap theorem, three replayed examples and two kernel counterexamples.

See [EXECUTION.md](EXECUTION.md) for the executable HOL4 evaluator, closure identity fix, stage decoder and live checks. Run ./deep-check and ./hol-check to replay both theories.

See [HOL4.md](HOL4.md) for the specialization theorem and replay instructions. Run ./hol-check to rebuild the HOL4 proofs for the shipped certificates.

 
Start with [PROOFS.md](PROOFS.md) for the unbounded Lean simulations, live Erlang handler proofs and their exact scope. Use ./prove for the proof suite. This release supersedes the earlier bounded-only reports below.

See [REFINEMENT.md](REFINEMENT.md) for the new effect tests, finite state comparison and symbolic checks. Run ./refine with Maude 3.5.1, OTP 27 including erlc, and libz3. The full ./check also needs these tools.
 
See [ASSURANCE.md](ASSURANCE.md) for the independent Maude models, replayable equivalence certificates and current evidence. Run ./verify to check shipped certificates without compiling or executing Shen. Run ./assure with Maude and the included reducers for the combined checks. The benchmark report and measured hashes are historical results from the previous Atlas build. This release rebuilt the binaries with certificate generation enabled.

A static Shen profile produces a working Raft KV cluster, including one residual state machine per voter, a linked OTP host, peer protocol, storage engine, client, launch scripts and systemd units. Start with [the benchmark](results/REPORT.md) or [the generated plan](build/fast/plan.json).

## Run a cluster

Use Linux x86-64 with glibc, Erlang/OTP 27, Python 3.11+, Bash and util-linux flock. Prebuilt files are included. Start in atlas.

```sh
sha256sum --quiet -c SHA256SUMS
cd build/fast
./raft/kv up
```

In a second shell in the same build/fast directory run

```sh
./raft/kv status
./raft/kv put tenant:42 "München 🌲"
./raft/kv get tenant:42
./raft/kv del tenant:42
./raft/kv get tenant:42
```

The final result is null. Use integers from 0 through 999999999 or strings up to 256 UTF-8 bytes. Prefix decimal strings with s: to preserve text. Reads enter the replicated log. Ctrl+C stops the launcher. Restart in the same directory to recover. A timed-out command may still commit.

## Change the system

Copy profiles/fast.shen to profiles/lab.shen. This example selects five voters, suffix replication, a journal, JSON peer messages and persistent TCP workers.

```shen
(sys.project [1 2 3 4 5] [delta wal json pooled] [local 19000 100 450 450])
```

From atlas run the following commands. Rebuilding requires erlc and the pinned Shen/JIT build. Use ./bootstrap once with Git, curl, make and a C toolchain or set JIT_ROOT to an existing Shen/JIT tree with build/shen-jit.

```sh
./bootstrap
./prepare
./compile lab
./verify-projections profiles/lab.shen
cd build/lab
./raft/kv up
```

| Input | What changes |
|---|---|
| IDs 1 through 3, 5 or 7 | Static full mesh, peer order, member identities, distinct votes and quorum match index. The three-member case reduces to a maximum. |
| full or delta | Full log per Append or suffix after the peer's acknowledged prefix. A prefix term mismatch requests a full repair. |
| snapshot or wal | Sync and rename a complete state file or sync a framed journal patch with a length check and CRC. Replay truncates incomplete tails. Invalid complete records stop recovery. |
| json or binary | Length-prefixed peer JSON or Erlang external terms. Local client and Shen port formats stay fixed. |
| short or pooled | One sender per message or one reconnecting worker per peer with a bounded pending queue. Under pressure it drops sends for later heartbeat repair. |
| local or hosts | Base port, tick, minimum election delay and random jitter in ms. Hosts adds one IPv4 address per voter. |

Each build includes the residuals and traces in out, a JSON plan, the linked host and the launchers. Stop a running deployment before recompiling its directory. Use a fresh directory for a different cluster. Changes to membership, storage or wire protocol require a coordinated migration. Never discard a member's durable state and restart it with its previous identity.

## What passes through the projections

1. In a fresh Shen/JIT process, proof/f3.shen specializes the online supercompiler against itself. The generator has 1,709 definitions, 178 generalizations and 156 folds.
2. In another process, system/f2.shen applies that generator to sys.language. The system compiler has 1,757 definitions, 106 generalizations and 123 folds.
3. In a third process, system/project.shen loads the generated system compiler and specializes one configuration per voter. This process needs neither the original interpreter nor the online specializer. It emits KLambda, Shen and traces. Calling each installed residual on an empty frame yields its static link plan. Ordinary frames drive the live machine.

The original compiler in base/online.shen still drives, whistles, generalizes and folds its own program. The application reuses the higher-order notification closures and ordered effects from base/raft/language.shen. See base/COMPILER.md for the underlying language and limitations. The separate verify-projections process compares generated compiler output with direct specialization, and generator output with direct self-application to the system interpreter.

Specialization spans two stages. Shen specializes voting, membership, quorum and the choice of backends. The Python linker checks all member plans for agreement and emits peer clauses, macros, module manifests, CLI settings, units and launch scripts. Erlang preprocessing selects implementations in system/transport.hrl and system/storage.hrl. Those implementations and the supervisor are handwritten. The online supercompiler does not interpret arbitrary Erlang, filesystems or OS services.

The closed Shen port caches state and returns a patch and ordered effects. OTP reconstructs the new hard state and syncs any durable change before releasing outbound messages or completing the call. Volatile vote and match tables are cleared on role or term changes. A failed port causes the supervisor to reload the member from storage. TCP delivery may be lost, duplicated or reordered. The application has no exactly-once retry guarantee.

## Deploy on separate hosts

Change the addresses in profiles/hosts.shen and compile hosts. The shipped version uses three distinct loopback addresses for testing. Copy the same build/hosts directory to /opt/atlas on each corresponding machine. Use launch-1, launch-2 and launch-3 on the respective hosts, with DATA_ROOT pointing to writable persistent storage, or install only the corresponding service-I.service unit on each host. The unit uses a dynamic user and a private systemd state directory. NOVA_PEERS can override the compiled addresses as an ordered comma-separated IPv4 list on all machines.

Peer I listens on its configured IP at base + 10 + I. Control stays on 127.0.0.1 at base + I. The bundled CLI expects local control sockets. For separate hosts, forward each remote control socket to its corresponding loopback port on one client machine. Only run kv up for a local cluster. The integration test runs the hosts profile on one machine. No remote machines or real systemd installs were used.

## Checks and measurements

Run ./check to rebuild all profiles, compare projections, exercise distinct voter thresholds, run differential replay and launch live fault tests. Run ./measure separately on an otherwise idle Linux host to replace the raw JSONL and generate results/REPORT.md. It binds ports in the 21000–21400 range. The timed client polls faster than the interactive CLI. Run ./probe to see the original OTP line buffer behavior. ./probe-release attempts 300 operations against the untouched build and exits with a diagnostic if it stalls. ./buffered changes exactly one peer listen option in a copy of the reference. The base directory retains the previous release and its checksums.

- results/refinement.log covers the generated programs, 40 deterministic replay seeds, live process loss, elections, conflicting writes, healing, UTF-8 data, restart and torn journal tails. The replay adapter expands compact effects and compares each transition to the previous three-voter reducer. It does not simulate storage devices.
- results/measured.sha256 identifies the measured executables. The initial subdirectory preserves a separate run before rebuilding the closed images. Rebuilds can change binary hashes. The release SHA256SUMS covers the packaged files.
- The legacy-compatible policy profile is called compat. Its wire and disk formats are Atlas formats. Do not mix versions in a cluster.

## Limits

Use on trusted, isolated networks with trusted clients. There is no transport authentication or encryption. Membership is fixed and all members are voters. The journal and replicated log grow without compaction. Lookup and some reconciliation work are linear. Full repair, restart and the local port have size and timeout limits including a 16 MiB frame ceiling. No log chunking or snapshot installation is implemented. Crash tests kill processes, not power. This is experimental software with empirical checks. There is no HOL4 proof of the new system or its host adapters. Runtime license notices are under base/licenses.
