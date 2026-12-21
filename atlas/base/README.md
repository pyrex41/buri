# Forge Nova • Raft

Three Erlang/OTP VMs run a replicated key-value store. Each VM owns a separate closed Shen/JIT process. The generated Shen code decides elections, votes, log reconciliation, quorum commits and lookups. OTP supervises that process, schedules timers, owns stable storage and sends messages. The Python client launches the VMs and submits commands. It has no vote.

## Run it

Use Linux x86-64 with glibc, Erlang/OTP 27, Python 3.11+ and util-linux for flock. The prebuilt images and BEAM files are included. From the unpacked folder run

```sh
sha256sum -c out/SHA256SUMS
./raft/kv up
```

In a second terminal in the same directory run

```sh
./raft/kv status
./raft/kv put tenant:42 "München 🌲"
./raft/kv get tenant:42
./raft/kv del tenant:42
./raft/kv get tenant:42
```

The last call returns null. Keys and values are nonnegative integers up to 999999999 or strings up to 256 UTF-8 bytes. Prefix a decimal string with s: to preserve it as text. Use Ctrl+C to stop the launcher. Restart in the same directory to recover from raft-data. Each member needs exclusive access to its own directory. Never erase the durable state of a member and rejoin it under the same identity.

**Try a partition.** Find the leader ID with status. For leader 2, run the commands below. The isolated member may still believe it leads. The client skips a member marked isolated. It only reports success for a committed proposal.

```sh
./raft/kv cut 2
./raft/kv put color green
./raft/kv status
./raft/kv heal 2
./raft/kv get color
```

**Run the automatic failure demo** with no manual coordination. This uses temporary directories, its own ports and Linux /proc. It kills only processes it started.

```sh
python3 raft/integration.py
python3 raft/replay.py
```

On an Apple Silicon Mac, Docker Desktop with amd64 emulation is an alternative. The Dockerfile packages the prebuilt Linux demo. The Docker route has not been tested here.

```sh
docker build --platform linux/amd64 -t nova-raft .
docker run -d --platform linux/amd64 --name nova -v nova-data:/app/raft-data nova-raft
docker exec nova ./raft/kv put greeting hello
docker exec nova ./raft/kv get greeting
docker stop nova
docker rm nova
```

## What the compiler added

The object language supports [lambda x body], [apply f arg] and strict [let x rhs body]. Closures can capture static and dynamic values, escape, and pass through other functions. The driver specializes the body under a fresh dynamic binding. The emitter lowers lambdas to KLambda closures and uses indirect application. It does not attempt arbitrary higher-order inlining.

[perform request] dispatches to a synchronous handler installed for the running isolate. [then first second] sequences effects left to right. Requests are residualized even when fully static. effects.shen supports scoped nested handlers with restoration on errors. There are no resumable continuations or static effect-row proofs. Read raft/effect-tests.shen and out/fx.kl side by side for an escaping closure that captures a runtime value and uses a specialized multiplier.

One unannotated online supercompiler S drives all three stages. No separate mix pass is used.

| Stage | Output | Where to inspect |
|---|---|---|
| S(S,S) | 1,709-definition generator | out/generator.kl |
| Generator applied to the Raft interpreter | 1,341-definition compiler | out/raft-compiler.kl |
| Compiler applied to member IDs 1, 2 and 3 | Three 27-definition transition functions | out/raft1.kl through out/raft3.kl |

The protocol is a fixed three-member family. Its static configuration is the member identity. The driver does not synthesize Raft from a prose description. The identity-specific outputs are packaged together in one closed reducer image. Each process selects its own function. raft/projections compares direct and generated residual data before linking. See COMPILER.md for syntax, the original three apps and the separate closed generator experiment.

## Protocol and trust boundary

* raft/language.shen represents state as [term vote role leader length newest-first-log commitIndex]. The follower, candidate and leader roles are 0, 1 and 2. Random election timeouts are 450–900 ms, checked on 100 ms ticks. A candidate votes for itself. One distinct positive peer vote is a majority. A newly elected leader appends a no-op.
* Replication sends the entire log from the empty prefix. It keeps a matching longer suffix on delayed shorter messages and refuses to replace a committed prefix. The leader advances on a durable follower acknowledgement for a current-term entry. This quorum logic only works for exactly three members.
* finish takes a closure over the reply destination or sender. The port records effects as data. OTP computes the durable delta, writes a temporary file, syncs it, renames it and syncs the directory **before** releasing network effects or returning a receipt. It also persists changed terms and commit indexes on paths without an explicit save request. The delivered evidence checks effect order and crash behavior. It does not prove power-loss durability.
* Every client operation, including a read, appends a log entry. The submission result is a term/index ticket. The client polls for commitment and checks the term at that index. The generated lookup scans the committed prefix as of the ticket. Reads therefore need a majority. There is no automatic resubmission or exactly-once guarantee. A timeout is ambiguous.
* raft/nova_member.erl uses TCP with line-delimited JSON. The default base is 18400. Client/debug connections use loopback ports base+1 through base+3. Peer traffic uses base+11 through base+13. The fault switch drops peer traffic in both directions.
* For three hosts, run ./raft/node ID BASE ABSOLUTE_DATA_DIRECTORY on each with NOVA_PEERS set to the same comma-separated list of three IPv4 addresses in member order. The client expects local control ports. Use SSH forwarding for remote control ports. Only loopback, including three distinct loopback addresses, was tested. There is no authentication, TLS or protection against hostile peers. Use an isolated, trusted environment.

## Tests and limits

The live run isolated a leader, left a conflicting write uncommitted, elected a replacement, healed and overwrote the minority entry. It also killed a Shen port and observed replacement inside the same VM, killed and restarted a leader, restarted all members and recovered a UTF-8 value. The final logs converged at index 31. See out/raft-live.log.

The deterministic replay scheduled 20,000 events over 40 seeds with loss, duplication, reordering and 629 simulated restarts. It compared state and ordered effects on 19,371 transitions against a separately lowered unspecialized version of the same source. Independent checks cover leader uniqueness, voting, monotonic terms and commits, log prefixes and acknowledgement order. Agreement cannot exclude shared specification bugs. No Raft safety proof, unbounded model check or linearizability proof is claimed.

This build targets experiments. Each proposal and heartbeat can copy the full log. Durable changes rewrite the full state. Lookups are linear. RPC and port frames are capped at 16 MiB and a large log can exhaust the limit or cause timeouts. No snapshots, compaction, incremental replication, membership changes or production access controls are included.

## Rebuild

With OTP 27 installed, run ./bootstrap and ./check using the prerequisites in COMPILER.md. To reuse local tools set JIT_ROOT to the Shen/JIT checkout and PYTHON to the Hegel-enabled interpreter. ./pipeline creates the generator. ./raft/build uses that generator, links the member functions and compiles the OTP modules. ./raft/check runs the Raft checks alone after ./pipeline. Rebuilding replaces out. Do not rebuild in place while the cluster is running.
