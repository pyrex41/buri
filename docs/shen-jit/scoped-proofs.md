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

For example, `python3 scripts/l3-work.py --packet primitive-arity primitive-arity.zip`
writes a new source archive. Extract it in an empty directory and read
`assignment.json` for the bounded goal, release and input hashes. Use
`scripts/bootstrap-hol4` with Nix or supply the pinned `HOL4_ROOT`.
Run `make hol-l3-021` to replay the prerequisite arithmetic proofs.
The packet contains the local models and samples. For implementation
correspondence also obtain the pinned Shen-JIT checkout and executable.
The worker should return a statement draft and explicit dependencies
for review. The archive grants no proof credit.

The selector and count publication packets include typechecked HOL4 statement drafts in
`migration/l3-drafts/`. Review the premises and dependencies before proof
development. The stack layout theorem imports the stack-save definitions.
The selector draft covers the unsigned bounds check and signed word load.
For the static table comparison, run
`python3 scripts/rv64-primitives.py SHEN_JIT_CHECKOUT LOCKED_ELF --check`
in the extracted primitive-arity packet. Its historical source is a data
input. The queue pins draft files separately from the proof manifest.
Both assignments remain UNKNOWN until their proofs replay.
