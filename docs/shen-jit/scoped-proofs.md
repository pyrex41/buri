# Production proof waves

Apply G1 to the exact v0.21 model statement and its dependency closure
for local HOL4 proof work. Retain the repository-wide G1 requirement for
historical discharge, migration parity and final qualification.

1. Check all release pins and exact closed terms against the independently
   reviewed manifest. Require model consistency and inspect the imported
   definitions and premises before attempting each local proof. Hold issues.
2. Develop isolated proof scripts. Replay from source against the original
   goals. Reject added assumptions, oracles and changed conclusions.
3. Record kernel results separately from review, reachability, implementation
   correspondence, RV64 refinement and independent replay. Continue all open
   historical capture and translation tasks separately.

## Replay and resume

Run `python3 scripts/production-wave.py` for per-goal assignments.
`eligible` means a reviewed local claim is ready for development,
`replay` identifies a checked-in proof candidate and `hold` blocks work.
The historical `proof_work` field controls historical jobs only.
The existing review archives accept inert data only.

Run `make hol-jit-entry021 SHEN_JIT_REPO=../shen-jit` with the pinned
commit available. The checker reads the original Git blobs, starts with
an empty build directory and compiles the pinned HOL4 sources. It inserts
the reviewed local proofs immediately before theory export, after the
original terms have been serialized. The HOL4 driver checks the exact
conclusion, hypothesis list and theorem tag. Its serialized conclusions
must match the original term fingerprints. The final JSON gives the
checked and pending sets for this run. Require success of the entire
command. Neither the scheduling file nor the review notes certify proofs.

To add work, put a reviewed SML source under `hol4/production`, name
its exact labels in `migration/production-wave.json` and call
`solve "label" tactic` for each. Shared lemmas inside one file are
local to that file. Use `python3 scripts/check-jit-entry.py ../shen-jit --record`
to rebuild and atomically replace the snapshot after successful replay.
Refresh the campaign with `python3 scripts/campaign.py --refresh` and
run the normal replay in a separate clean workspace to compare results.
Never load a returned proof script directly from a packet.

The [separate inline review](../../migration/inline-model-review.json)
permits only the projected allocation-failure statement. Retirement of
native owners during collection remains an implementation gap.

## Arithmetic continuation packets

Run `python3 scripts/l3-work.py --ready` for independent statement drafts.
Omit `--ready` to include every dependency and blocked packet. The script
checks the pinned source files, manifest references and task order. It
does not replay HOL4. Run `make hol-l3-021` for kernel reconstruction.

Each agent owns one task ID and its theory fragments in an isolated
workspace. Start with the named empirical source and the exact prerequisite
statements. Check the whole premise set and obtain independent review of
typed goals before discharge. Include a witness or an explicit reason the
domain is empty. Keep counterexamples scoped to their model. Record the
reviewed statements and replayed conclusions separately. The integrator
updates the queue and runs `python3 scripts/campaign.py --refresh` followed
by `make check-work check-packages`.

### Sending one assignment to a worker

For example, `python3 scripts/l3-work.py --packet raise-frame raise-frame.zip`
writes a new source archive. Extract it in an empty directory and read
`assignment.json` for the bounded goal, release and input hashes. Use
`scripts/bootstrap-hol4` with Nix or supply the pinned `HOL4_ROOT`.
Run `make hol-l3-021` to replay the prerequisite arithmetic proofs.
The packet contains the local models and samples. For implementation
correspondence also obtain the pinned Shen-JIT checkout and executable.
The worker should return a statement draft and explicit dependencies
for review. The archive grants no proof credit.

For the static arity table comparison, run
`python3 scripts/rv64-primitives.py SHEN_JIT_CHECKOUT LOCKED_ELF --check`
in the extracted run-arity-connection packet. Its historical source is a data input.

### Worker assignment

Run `python3 scripts/l3-work.py --wave _build/next-wave` with a fresh
directory name. The resulting index.json records each assignment ZIP
and its SHA-256. The command packages ready work only. It neither
launches workers nor marks a packet complete.

Use Luna (gpt-6-luna high) for code generation, proof authoring and repairs.
Assign up to ten independent packets per wave as slots permit. Use Astra
(gpt-6.3-astra low) only for independent review, advice and strategy. Keep the
author and reviewer separate. A first pass may return a blocker or a statement
draft. Run the statement-only harness before proof development. Record
the emitted term digest with the review and repeat review after any
change to a proposition. A worker report never grants theorem credit.

## Comparing returned statement sets

The allocator guard packet includes the reviewed terms and the source
hashes for its eight goals. Compare a worker's independently emitted terms
with the frozen copy in the original packet. For the local Replay.sml
harness that writes the Entry021 namespace, run

```sh
python3 scripts/compare-l3-terms.py \
  migration/l3-drafts/vm-root-allocator-guard/reviewed.tsv \
  worker/buriL3AllocatorGuard021.terms \
  --source AllocatorGuard021 --target Entry021 --partial
```

Omit `--partial` to require all eight statements. Duplicate labels,
unexpected names and changed term bytes fail either way. This comparison
checks only serialized statements. A worker can copy them without proving
anything. Replay the proof sources independently in HOL4 before crediting
any theorem.

## Replaying allocator proofs

Run `make hol-l3-021` for the full inventory. Its 304 L3 targets include
eight allocator guard, four malloc prefix and four growth statements.
The preflight checks the reviewed statement hashes against the registry.
HOL4 then rebuilds each theory and checks the proofs. The checker compares
the emitted typed statements with the original reviewed bytes after
restoring their original namespace. Pending goals fail the replay.

For a shorter check, `make hol-allocator-candidates` builds prerequisites
through Store and checks the guard and malloc prefix. It omits growth
and cannot certify the full inventory. `make hol-growth-candidates`
runs the full inventory and additionally reports each allocator packet.

The guard theory proves `allocator_nonnull_prefix_to_size_guard` by composing
two entry instructions, nine saves and three threshold instructions.
The checker requires empty hypothesis lists on the store-order helpers
as well as on the final theorems. The proof uses the actual disjointness
premise in scope for the eight byte lanes of each store.

HOL4 applies the prefix theorem to derive both exit witnesses and
`root_growth_nonnull_guard`. Zero bytes take the branch and equality
at the threshold falls through. The witness pointer is synthetic. The
27-step growth result instead quantifies over the states satisfying
`rootGrowthFull021`. Neither result establishes a valid allocation or
a return to the caller. The malloc packet now checks its 11-step prefix,
the comparison step and both 12-step witnesses. The address and
execution assumptions apply separately at each packet entry. A proof
that the caller establishes those assumptions remains necessary.
