# Búri migration to HOL4 and Shen/JIT v0.21

Proposed 2026-12-19 against upstream Búri `47491e2`. This replaces the order of
work in TODO.md once adopted. Keep the existing evidence and commands available
until cutover. No proof claim changes with this plan.

**First milestone — every theorem has a reviewable HOL4 goal, zero ported proofs
required.** Stop for statement review here. A stub is a typed, closed HOL boolean
term with provenance. It cannot supply a theorem to a downstream proof.

## 1. Freeze the evidence and inventory the whole repository

* Preserve the original source tree, pins, builders, reports and mutation fixtures.
  Run the legacy gates in their supported environments and record failures and
  unavailable lanes separately. Reconcile scripts/prove, scripts/check-shen-jit.sh,
  Makefile, CI and report consumers against actual compiled modules.
* At this revision 358 tracked .v files span rocq (244), ports (33), spikes (80)
  and tests (1). Audit_Jit.v alone has 915 Print Assumptions lines. Neither
  number counts distinct theorems. Export declarations and dependencies from
  elaborated Rocq environments, including local lemmas, section parameters,
  obligations, aliases, instances, generated facts and assumptions. Cross-check
  against tracked sources and build-time generators. Inventory unbuilt files
  explicitly. Separate negative fixtures from intended results.
* Give each result a stable qualified ID plus revision, source span, fully
  elaborated type and definition hashes, dependency IDs, assumptions, evidence
  kind, lane and audit membership. Record generated families with each instance.
  Reconcile duplicates, missing modules and cycles. Unresolved entries block
  completeness. Preserve Scheme, CL, Arm, reference compiler and experimental
  scopes even while prioritizing JIT. No silent retirement of inconvenient goals.

## 2. Freeze a second runtime target before translating versioned claims

Use tizoc/shen-jit v0.21 at `264d552e81bbd81e7005620435379cd84c62cadd`.
The next main commit at inspection changed documentation only. Keep v0.6
`934cfa5` as a separate historical target. Distinguish the host running Búri,
the ANVIL search environment and the exact binary under verification.

1. Add versioned lock entries and output directories. Resolve the actual kernel,
   generated sources, flags, compiler, dependencies, architecture and image
   bytes for each. Rebuild saved images. v0.21 format 8 changes float-load and
   float-store encodings even though the symbolic instructions stayed the same.
2. Inspect ports/shen-jit/build.sh and the RV64 arena patch against the new
   runtime. Re-establish the static musl RV64GC build, document any patch delta,
   compare two clean builds at the canonical path and run under QEMU. Record
   binary hashes and arena assumptions. Keep binary claims UNKNOWN on failure.
3. Capture fresh kernel definitions, lowering traces and bytecode. Diff primitive
   contracts, evaluation and exception behavior, numbers, objects, GC, image
   decoding and native emission. Recompute the denominator and residuals.
   Never transfer 148/955 to the new build. Run host tests and conformance.
4. Keep original goals intact. For each affected statement add a linked v0.21
   goal with the changed definitions and hypotheses visible. Share a generic
   theorem only with explicit instantiation obligations for each target.

## 3. Build definitions and stubs, then stop

Pin HOL4, Poly/ML and Holmake in a reproducible build. Inspect
`spikes/verified-backend/hol/klfragScript.sml` for build conventions. Its tiny
CakeML fragment has a separate semantics. Keep CakeML optional.

* Port definitions in dependency order. Start with syntax, values, environments,
  stores, outcomes and traces, then evaluation relations, certificate predicates,
  compiler and port models. Preserve left-to-right effects, lexical capture,
  exceptions, divergence and exact numeric domains. Keep executable semantics,
  adapters and certificate construction in Shen. Record how each logical
  definition corresponds to its executable counterpart.
* Review dependent indices as explicit predicates or well-formedness premises,
  empty types as represented subsets, partial computations as relations or
  explicit outcomes, and Prop/Type distinctions individually. Check for vacuous
  premises, altered quantifiers, implicit choice and strengthened preconditions.
  Use conservative datatype and inductive definitions. Allow only foundational
  work needed to define terms. Flag unresolved termination or representation
  issues as blocked. Never fill a missing definition with an unconstrained symbol.
* Store goals in separate ML data modules using HOL quotations with explicit
  binders and types. No cheat, admitted facts, new axioms or assumed predecessor
  theorems. A dependency is an ID. Expand statement aliases such as
  `JitKRef.JitKRef.adequacy_statement sealed D` for side-by-side review. Pilot one such
  goal, one ground certificate and one non-JIT result, then cover every lane.
* Proposed `make hol-statements` builds definitions and checks goal types,
  closure, declared constants, fingerprints and complete mapping in both
  directions. Reject missing IDs, placeholders, duplicates, stale dependencies
  and changed statements. Exercise these failures in CI. A human reviews the
  semantic translation, including one-to-many mappings. Type checking alone
  cannot establish cross-logic equivalence.

**Review gate.** Publish the source-to-goal ledger, definition correspondence,
version delta, assumption diff and coverage by lane. Require zero unmapped
results and zero unresolved stubs. Separate statement review from proof state.
All unproved goals remain UNKNOWN. The statements job cannot satisfy make prove.

## 4. After review, pilot ANVIL and reconstruct proofs in HOL4

At pyrex41/ANVIL `a17782c`, flake.nix pins JIT 0.21 and kernel 43.9.
Its planner, equational search, induction, case splitting and THORN transcripts
are candidates for proof discovery. The [synthetic bridge](../migration/ANVIL.md)
checks CoST plans in Shen and runs THORN on their steps. Use `make cost-shen`
for interactive development and `make cost-replay` for independent HOL4
reconstruction. Extend the supported rules only with explicit kernel replay.
A transcript alone cannot close a Búri obligation.

1. Start with bytecode symbol round trips, a list or environment induction and
   a branching lowering rule. Compare HOL4 alone with HOL4 plus ANVIL under
   equal time and memory limits. Measure replayed goals, time, proof size,
   unsupported steps and failed reconstructions. Test a false variant of each.
2. Export only typed goals and eligible proved dependencies to an optional
   pinned ANVIL process. Return bounded inert steps naming substitutions,
   rewrite directions, positions, side conditions and induction cases. Shen
   constructs certificates. A fixed HOL4 adapter reconstructs each inference
   using kernel rules. Never execute supplied ML or accept a THORN verdict.
   Reject forged IDs, capture, dropped cases, wrong versions and open hypotheses.
3. Keep search off the clean replay path. Expand support only where replay
   succeeds and saves work. Follow the dependency graph through evaluator and
   checker soundness, KRef compatibility and fundamental property, lowering,
   emission and version-specific instantiations. Track other lanes independently.

## 5. Cut over only on replay evidence

Proposed `make hol-prove` checks the exact registered conclusion up to alpha
conversion, no open hypotheses, approved foundations and transitive provenance.
Rebuild in a fresh pinned environment without search or cached theories.
Specify and validate a separate proof-object checker for independent replay
before retiring the existing independent check. A second HOL4 build alone
does not deliver that guarantee.

Port mutation tests and add statement drift, stale image and false coverage
cases. Preserve UNKNOWN, unsupported, exhausted and rejected outcomes. Report
ground checks, sampled runs and universal proofs separately. Require per-lane
parity against the frozen baseline and fresh evidence for new claims. Then
switch bootstrap, prove, check-shen-jit, check, report and CI together, update
AGENTS.md, README, TODO, BUILD, TRUST and STATUS, and archive the reproducible
Rocq baseline. Keep rollback possible by revision and lockfile.
