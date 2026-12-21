# Atlas effect and protocol refinement

## Reproducing the evidence

Start in atlas. Python 3.11+, Linux x86-64 with glibc, Bash, Erlang/OTP 27 including erlc, Maude 3.5.1 and libz3 are required for the combined refinement run. On Debian the solver library is libz3-4. Z3_LIB may point to its shared library. Keep the Maude distribution and its bundled .maude files together.

```sh
sha256sum --quiet -c SHA256SUMS
export MAUDE=/absolute/path/to/maude
./refine
python3 refinement/mutations.py
```

The separate ./verify command still needs only Python and sha256sum. ./assure retains the earlier certificate, model and replay checks. ./check rebuilds all projections and runs the full suite including the new checks, disposable mutants and live clusters. Install libz3 and OTP first. ./bootstrap installs local Maude and Shen/JIT. See ASSURANCE.md for the original models and proof boundary. No HOL4, Lean or Lynx installation is required.

## Handler contracts

refinement/run compares each selected build's sources against system and compiles disposable test copies of the actual OTP module with private test access. A journal-only hook wraps file:sync. A successful call reaches the filesystem and posts a marker. A simulated failure returns EIO. The test harness observes the outbound mailbox and the real closed Shen port. The instrumentation stays out of deployed BEAM files.

| Contract | Evidence | Remaining assumptions |
|---|---|---|
| Successful persistence precedes a vote or Append reply | Both paths reach sync before send. Injected EIO aborts each step with no send. Successful records recover the expected durable fields. | OS and device honor sync. An unacknowledged write may survive a failed sync. |
| WAL recovery yields the last complete record prefix | 295 byte cut points of a six-record history checked against independently listed full states, including a conflicting uncommitted suffix and commit-only updates. The recovered file bytes equal the complete prefix. | Prefix tears, a functioning filesystem, and exclusive ownership. This cannot detect loss of entire complete records. |
| Complete corrupt records fail closed | One low bit flipped at each of 294 byte positions, plus wrong identity and a CRC-valid committed overwrite | CRC is not authentication. Corruption coverage is finite. |
| Codec round trip and rejection | 202 peer frames per codec, including all 256 byte values, empty data and integer limits. Truncation and added junk rejected. | Application data are lists and bounded integers. Only the supported schemas are tested. |
| Delta Append has the effect of full Append | 1,140 cases with lengths 0–8, every shared prefix length, 0–3 divergent follower entries and every leader commit index. Compare header, expanded log, match marks and ordered effects on the actual Shen port. A previous-term mismatch exercises repair. | Equal term at a shared index implies the same prefix, a Raft invariant. The comparison starts with a zero follower commit. |
| Delivery may lose messages but cannot invent a payload | Real loopback sockets check segmentation, coalescing, repeated messages, source-IP filtering, length limits and invalid frames. A suspended worker admits 32 sends and drops the next. A missing receipt forces reconnection on the following send. | Trusted network. No fairness, cross-connection ordering, exactly-once delivery, or authenticated identity guarantee. |

The fast profile exercises ETF, pooled transport, suffixes and the journal. Compat uses JSON, one-shot connections, full replication and snapshot replacement. Its 1,140 full-path cases are a control. The transport receipt acknowledges acceptance by the peer handler. Only the Raft acknowledgement can advance the leader's match index.

The production decoder now requires the ETF decoder to consume the entire frame. The peer service sends its transport receipt only when the member accepted the message. WAL replay checks vote/term consistency, commit monotonicity, stored identity and retained committed data. Failed recovery closes its handle. Live updates check the committed prefix whenever the retained count falls below the old commit.

Four disposable variants remove the sync, accept trailing ETF bytes, understate the matched prefix, or raise the queue limit. All must fail in the corresponding check. Results are in results/refinement.log.

## Finite forward simulation

simulate.py asks Maude to exhaustively search the base model and print its actual graph. The checker parses all 21,590 states and 86,013 distinct source-to-target arcs. It does not construct an expected graph from a second copy of the Maude rules.

For each abstract state, the driver enumerates a finite environment of 146,589 event instances overall. It runs the certified fast three-voter reducer from each distinct local input, memoizing 1,566 local cases. The 5,040 concrete evaluations vary leader hints and the admissible match tables. The test checks that these hidden choices agree on the abstract outcome and that their successors stay within the chosen representation. It retains identity, term, vote, role, ordered no-op log and committed prefix. A Boolean per sender represents an outstanding positive response. Historical leader and commit fields are observer variables reconstructed by the driver. Successful request handling creates a pending reply. Ack consumption, restart, term change and drop clear it.

For every state s the checked equality is

```
projectedSuccessors(s) minus {s} = MaudeSuccessors(s) minus {s}
```

The initial state matches. By induction over this finite transition system, every finite path generated by this environment has a matching abstract path up to stuttering. This is equality of projected successor sets, with action labels erased. The event scheduler and abstraction code are trusted. It tests both possible peer identities for a pending positive reply, since a single distinct peer suffices here. Term observation is a separate event, and the driver constructs the allowed protocol requests. It does not enumerate arbitrary packets from a real network. The larger delayed-message model remains an independent model check.

## Beyond the bounds

symbolic.py reads the pinned expanded Shen core, symbolically evaluates selected functions and emits results/rules.smt2. Each obligation first checks that the assumptions are satisfiable and then searches for a counterexample. The SMT-LIB file can also be run directly with z3. The solver found no counterexample for eleven obligations. A control that removes the current-term requirement has a counterexample.

* Two RequestVote checks compare vote eligibility and the resulting vote against lexicographic log freshness for empty and nonempty local logs. The candidate role makes the success branch observable.
* One advance check uses arbitrary valid commit bounds and an uninterpreted term lookup. Dropping d newest entries is summarized as a lookup at index n minus d.
* Three mark checks and three tally checks use the actual three-, five- and seven-voter branches. They compare per-peer maxima and the resulting leader commit with a majority defined by counting peers at or above a candidate index.
* Two independent arithmetic lemmas establish odd-majority intersection and the shared-prefix index identity used by suffix reconstruction.

Integers are mathematical integers. Applying these results to the runtime requires representable intermediate values, well-formed inputs and the stated log indexing convention. The symbolic interpreter projects finish to its returned state, so it makes no claim about its effects. The SMT obligations have no two-term bound. Their scope is local, and the translator and solver are trusted.

## Starting point for the general proof (superseded by PROOFS.md)

The current Maude model has no transition for a third election term or an arbitrary client command. A direct identity mapping of terms and logs therefore cannot relate every Atlas execution to this model. To generalize, introduce unbounded logs and terms, client entries, distinct voter sets and a multiset of tagged requests and replies. Use ghost state for durable prefixes, pending writes and the effects that have actually been released.

The simulation relation must connect a concrete node's recovered hard state to the abstract durable prefix, and its volatile role and match table to the current election. Every accepted acknowledgement needs a witness to a durable prefix of the responding member. Every queued payload must correspond to a previous abstract send. A write or transport operation may take several internal steps. Identify its abstract commit point, prove each concrete step preserves the relation or matches an abstract step, then prove restart restores it for every admissible crash cut. Progress would need separate fairness assumptions.

### Pure Erlang proof boundary

system/atlas_log.erl is used by live replication, state patching and recovery. The subsequent Lynx proof run is documented in [PROOFS.md](PROOFS.md). See the [Lynx introduction](https://dashbit.co/blog/formally-verifying-erlang-elixir-programs-with-lean) for its coverage of pure code and external I/O limits.

Write newest-first logs as L = D ++ P and F = E ++ P with length(P) = k. Splitting L at length(L) minus k returns D and P. Removing length(F) minus k elements from F returns P. Therefore patch(length(F), F, k, D) returns D ++ P = L. This argument works for arbitrary finite lists. The term test in matches alone cannot establish equality of P. That step needs the distributed log-matching invariant. Likewise, proving that a successful patch preserves a committed prefix cannot establish that a disk flushed it. These boundaries separate useful source-level proof obligations from network and storage assumptions.
