# Búri verification campaign

See the [execution plan](shen-jit/plan.md) for the starting wave and acceptance criteria.

Copy the entire block into Codex from the Búri repository root. Use the same invocation to resume after a handoff.

```text
/goal Establish independently replayable HOL4 proofs of end-to-end correctness
for production Shen-JIT v0.21 executing actual RV64GC machine code, including
the complete Shen language, kernel, runtime, bootstrap, self-compilation
and dynamically generated code. Drive the campaign through G0–G8.

Start by reading AGENTS.md, docs/shen-jit/plan.md, docs/SHEN-MACHINE-CODE.md, docs/HOL4-MIGRATION.md,
migration/ANVIL.md, migration/PACKAGES.md, migration/campaign.json and
migration/queue.json. Inspect local changes and fetch upstream safely.
Preserve uncommitted work and the pinned release. Identify the exact revision,
revalidate evidence and run make check-work, make check-packages and
python3 scripts/proof-shards.py --summary. Reproduce failures before relying
on previous reports. Prioritize production v0.21 and RV64GC work. Use
`python3 scripts/hol-queue.py --jit` for historical prerequisites, including
partial translations and missing query captures. Keep unrelated ports in
the full migration ledger. Their progress cannot establish JIT correctness.
Check version differences before transferring any historical claim.

HOL4 is the sole final proof authority. Use Rocq only to reproduce historical
evidence, recover statements and audit assumptions until migration parity.
Write new proofs for HOL4. Use Shen for executable specifications, proof plans
and certificate construction. Keep search outside the trusted kernel.

Run the following work as a dependency graph.

G0. Reconcile every historical definition, theorem, dependency, assumption,
counterexample and evidence boundary against source and compiled declarations.
Make toolchains reproducible. Build pinned v0.21 twice and recapture artifacts.
Recheck migration/rv64-primitives.json with make check-rv64-primitives.
Account for moved, added and removed slots in the actual image and runtime.

G1. Port semantic definitions and register every historical statement as an
exact, closed, well-typed HOL4 proposition with its original quantifiers,
premises and scope. Register additional production obligations separately.
Independently review coverage and semantic correspondence, including dynamic
application, thaw, tail-call-value and incompatible invariant premises.
Require machine-checked total statement coverage and independent approval
before historical proof discharge and final qualification. For local production
model proofs apply docs/shen-jit/scoped-proofs.md to the exact dependencies
of each reviewed goal. Keep untrusted packet returns inert. Never bypass
a gate by editing its status.

G2. Make the Shen proof assistant a first-class deliverable. Develop typed
CoST proof plans in Shen, ANVIL discovery and THORN subgoal search. Support
binders, capture-avoiding substitution, rewriting, congruence, normalization,
induction, generalization, inversion, cases, arithmetic, words, symbolic
execution, simulations, lemma discovery and incremental repair. Improve
pyrex41/ANVIL in its own repository and regression-test nested THORN search.
Reconstruct every accepted certificate in HOL4 and check the exact conclusion,
dependencies, substitutions and assumptions. Discharge valid historical
obligations in dependency order. Preserve counterexamples and separately
justify repairs. Retire Rocq only after independent migration parity.

After G1, run G3 and G4 alongside G2. Start G5 and G6 once the required
G3 and G4 interfaces are available.

G3. Verify production parsing, expansion, typing, KLambda lowering, lexical
environments, closures, primitives, numbers, effects, exceptions, evaluation
order, transformations, bytecode, image construction, decoding and loading.
Bind each model to its actual implementation and artifacts.

G4. Evaluate and pin reusable HOL4, Sail and CakeML machinery. Cover every
RV64GC instruction and extension used, instruction decoding, floating point,
registers, memory, control flow, ABI, stack discipline and executable loading.

G5. Establish a global runtime invariant over actual tagged values, heaps,
allocation, GC roots and relocation, closures, globals, unwinding, helpers,
foreign calls and operating-system interactions. Prove preservation.

G6. Study anthropics/rattle. Use per-function simulations and a common
implementation theorem for a verified baseline emitter and a verified
translation validator for production output. Start with universal arithmetic
and extend through the full language. Cover selection, optimization, registers,
spills, branches, calls, tail calls, relocation and exact emitted bytes.
Prove production coverage separately from validator soundness.

G7. Compose G3–G6. Verify dynamic generation and installation, permissions,
cache synchronization, relocation, lifetime, invalidation, mixed execution,
recursion and interpreter/JIT transitions. Connect the kernel, compiler
bootstrap, self-compilation and actual executable entry point.

G8. Require G2–G7 and four distinct universal HOL4 results.
1. Every accepted artifact implements its specified semantics.
2. Every supported well-formed program compiles with adequate resources
   and every possible production output satisfies the contract.
3. Every permitted execution from the actual executable entry preserves
   Shen behavior, values, exceptions, effects, order, scope and memory safety.
4. Prove progress, resource adequacy, defined exhaustion behavior,
   termination and divergence correspondence.

Organize work for independent agent runtimes throughout the campaign.
Use Luna (gpt-6-luna high) for code generation, proof authoring and repairs.
Use Astra (gpt-6.3-astra low) only for independent review, advice and strategy.
Keep reviewers separate from authors and repairers.
Assign up to ten independent packets per wave. Skip Sol.
Use isolated jj workspaces, explicit owners, disjoint write sets and separate
reviewers. From a clean fixed revision generate a fresh directory with
python3 scripts/proof-package.py bundle --jit _build/packages-RUN_ID
using a unique RUN_ID. Preserve index.json and archive hashes. Give definitions-only dependencies a separate module owner. Assign one ZIP
per packet worker with one to four fixed goals, stage, dependencies, time and token
budget. Follow migration/PACKAGES.md for export, receive and replay.

When a bounded task stalls, preserve the exact remaining goal, partial work,
blocker and next attempt. Quarantine partial returns, requeue the task and
continue independent work. Revisit deferred dependencies as soon as ready.
Review source patches separately. Never execute returned scripts or trust
worker verdicts. Keep reusable automation and general lemmas under review.
Inspect ../meta-spec main and local work and available algorithmic proofs as
optional resources. Track provenance and independently reconstruct any reuse.

Maintain a machine-readable ledger and resumable queue for every gate.
Commit coherent milestones, verify integrated diffs and run applicable
repository checks. Update docs/STATUS.md when the proven boundary changes.
Report exact revisions, changed obligations, tests, remaining gaps and next
unblocked assignments. Distinguish universal and conditional proofs, ground
derivations, observations, counterexamples, rejected evidence, exhaustion,
unsupported cases and unknowns.

Never use cheats, admissions, new axioms, weakened scope, hidden assumptions
or fabricated evidence. Prove premise satisfiability, reachability and
non-vacuity. If production is wrong, preserve a counterexample for the exact
release. Qualify any authorized correction separately. Document and minimize
hardware, OS and foreign-service assumptions.

Before declaring completion, independently rebuild and replay from clean
sources without ANVIL, THORN, caches or existing theory objects. Audit assumptions
and correspondence. Mutate programs, compiler passes, plans, certificates,
conclusions, instruction bytes and runtime transitions. Enforce regression
checks in CI. Publish a verification report and machine-readable manifest
binding each claim to exact sources, theories, images, binaries and generated
code. Tests, QEMU runs, fragments and partial validator coverage cannot close G8.

Continue autonomously until all completion criteria hold or a genuine external
blocker requires my intervention and independent work is exhausted. In that
case record reproduction steps, attempted recoveries, affected obligations
and the smallest decision or resource needed to resume.
```
