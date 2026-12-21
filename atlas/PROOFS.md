# Atlas unbounded refinement and Lynx proofs

## What passed

Lean 4.36 checked a forward simulation between two formal protocol semantics for arbitrary terms, log lengths, peer lists and histories. It also checked that an individual node retains its committed prefix along a valid history. Lynx checked laws over production Erlang functions compiled from system/atlas_log.erl and system/atlas_effects.erl. The build passed all three Futamura stages and validated all 23 certificates.

The protocol proof uses manually formalized definitions. The link from those definitions to the executable Shen and Maude programs has differential evidence. An automatic, verified translation of both source languages into Lean is still open. The handler proofs use Lynx's actual Core Erlang translation. This distinction matters when deciding which artifacts to trust.

## Read the results

| Artifact | What to inspect |
|---|---|
| verified/lean/Refinement.lean | All protocol definitions and proofs in one file. Imports only Std. |
| verified/atlas.maude | Executable specification with arbitrary natural-number terms, marks, client command labels and oldest-first logs. The earlier bounded models remain separate. |
| verified/lynx/atlas_laws.erl | Ten runnable Erlang predicates. |
| verified/lynx/postlude/Atlas.lean | Twelve kernel-checked theorems and helper lemmas about the translated functions, including arbitrary-length log round trips. |
| verified/lynx/generated | Lean translations rendered by Lynx. The test run regenerates them from the actual Erlang. |
| results/checked-lean.log | Axiom audit, four-way differential results and uncached Lynx reports. |
| results/verified-build.log | Three projections, certificates, finite models, Z3 checks, handler faults, differential replay and live cluster tests. |
| results/lean-negative.log | Rejection of a changed queue threshold and reversed sort order in temporary copies. |

## Protocol proof

The concrete model stores the newest entry first. Its insertion sort computes the quorum index by a descending rank, with a special case for two external voters. The abstract model stores the oldest entry first. It counts the peers supporting each threshold. The abstraction reverses each log, including the logs in outstanding Append messages. The peer identifiers and per-peer evidence are preserved. Indexed voters are represented by a node function and a membership predicate. The parameter k means k+1 external acknowledgements, so three, five and seven voters use 0, 1 and 2 respectively.

The rank proof is inductive over lists of arbitrary length. For every positive index t, rank at position k is at least t exactly when strictly more than k marks are at least t. This gives equality with the abstract threshold scan. The log lemmas handle shorter identical prefixes, replacement of a divergent suffix, rejecting committed conflicts, checking the current term before advancing commit, and preserving emitted messages. Two views share common definitions for operations such as higher-term handling and reset.

| Theorem | Scope |
|---|---|
| local_simulation | Projecting a concrete step gives the abstract step for every node, event, voter ID and threshold, including rejection. |
| forward | Every cluster transition has a matching abstract transition. |
| unbounded | Induction over arbitrary finite executions. |
| infinite_simulation | Pointwise simulation of every step in an infinite execution indexed by natural numbers. No fairness assumption. |
| shen_prefix | A successful step preserves the old committed prefix and produces a valid commit index for a valid state and message. |
| history_prefix | From valid initial commit bounds on nodes and queued Append messages, every later state remains valid and each node retains its starting committed prefix. The theorem applies again at any suffix of the history. |

The cluster environment can choose any eligible voter, drop a queued packet, deliver it out of order, or retain it for repeated delivery. Broadcast is modeled as a retained message that may be delivered to several voters. Crashes reset volatile fields and retain durable fields. Each reduction is atomic. The simulation preserves the projected protocol messages. Timer effects, the local key-value lookup API, arbitrary OS failures and exact disk-write schedules lie outside this relation. A committed-prefix conflict yields no successful step. The theorem does not establish that conflict is unreachable.

The audit permits only propext, Classical.choice and Quot.sound. No new proof axioms, holes or HOL4 dependency are used. A proof of agreement between different voters, leader completeness for the unbounded protocol, linearizability and liveness would require further invariants. In particular, the claim that a matching previous term identifies a whole common prefix needs a log-matching argument across all histories.

## Linking models and code

verified/cross.py drives the generated reducer ports for three, five and seven voters and all 15 identities. verified/lean/Bridge.lean evaluates both formal semantics against each observed result, then emits concrete equality queries for Maude. The runnable suite checks 3,159 cases covering nine event classes, including seven successive elections per identity, restarts, client commands and term numbers up to 74,522. It compares state, vote, role, leader hint, log, commit, per-peer marks and protocol sends. The sampled client commands are triples of small natural numbers, packed into an opaque base-billion label for Maude. The zero label is the election no-op. Test cases include numeric CRUD commands. Binary/string payloads are addressed separately by the handler and live tests.

The previous 21,590-state finite simulation, 160,634-state delayed-message check and 4,395 specialization equations remain active. verified/source.sha256 pins the protocol files used for the comparison. Hashes detect drift and carry no semantic guarantee.

## Erlang proof boundary

The cache-disabled Lynx run compiles the same Erlang files as every deployed profile with debug info, obtains Core Erlang via the BEAMs and checks the translated modules and laws. The pure decisions are called by the running OTP handlers.

* For any proper lists of entries, patchOK proves that replacing a divergent newest segment yields the specified new log. suffixOK, suffixEmpty and matchesOK establish splitting and previous-term behavior. preservesOK establishes acceptance of logs sharing their retained prefix. roundTrip composes split, matching and reconstruction for an arbitrary nonempty common prefix whose first entry exposes a term. The common prefix is a premise.
* plan checks exact equality of the durable descriptors before skipping persistence. release and fail check the success and error decisions for arbitrary effects. frame checks that the decoder consumes the whole payload. queue proves the admission predicate for every integer queue length, including negative values.
* The other five Erlang laws use fixed log shapes with arbitrary Erlang terms. The postlude supplies the inductive list proofs. The 12 postlude results include implementation lemmas for OTP lists.

The proofs rely on Lynx's translation and runtime model, the Erlang compiler and Lean's kernel. They do not prove that a device flush succeeds, that actual network traffic is authentic, that decoding always produces a valid message or that OTP executes each effect exactly once. Sync failure injection, WAL cut points and real loopback tests supply separate evidence. Earlier benchmarks predate these changes.

## Reproduce

Use Linux x86-64 with glibc, Python 3.11+, Bash, git, curl, GNU tar, sha256sum, Erlang/OTP 27.3.4.1 including erlc, crypto and the compiler source headers, Elixir 1.19.5 built for OTP 27, Lean and Lake 4.36.0, and Maude 3.5.1. The compiler requires compiler/src/core_parse.hrl from the matching OTP source distribution, usually packaged in erlang-src. The exact Lynx revision is 0713aa301adb349e2d918c4e46120cb207f19f97. The archive includes the generated proof sources and application binaries. Large toolchains are external.

Run from the extracted atlas directory. Check hashes before regenerating output.

```sh
sha256sum --quiet -c SHA256SUMS
lean verified/lean/Refinement.lean
./verified/build-lynx
export MAUDE=/absolute/path/to/maude
./prove
./verified/negative
```

The standalone Lean command checks the protocol theorem without Lynx, Maude, OTP or Shen. The Lynx build script fetches the pinned revision, compiles the translator and builds its Lean runner. For an existing build with ebin and Lean/.lake, export LYNX_ROOT to its absolute root and skip the build script. For the negative checks with the default build location, set LYNX_ROOT to the same pinned directory, or use the script's default. To run only the handler proofs, invoke verified/lynx/run.

To regenerate the application as well, follow README.md for Shen/JIT, Maude, libz3 and OTP. Run ./check and then ./prove. The older ./verify is still available without either Lean or Lynx.
