# From Shen source to executing RV64 machine code

This plan extends [the HOL4 migration](HOL4-MIGRATION.md). Its end point is a
HOL4 theorem about every permitted execution of the actual Shen/JIT v0.21
RV64GC system, including code generated after startup. The migration has its
own completion criteria. Finishing it leaves the native proof work open.

## Starting point

At Búri `88caba9`, [the queue](../migration/queue.json) records partial
elaboration and unknown runtime qualification. Two identical builds and
QEMU checks are empirical evidence. The [ANVIL fixture](../migration/ANVIL.md)
now includes synthetic Shen plans replayed in HOL4. Neither result proves a Shen program.
Keep historical v0.6 claims separate from the [v0.21 target](../ports/shen-jit/v021.lock.json).
Recheck this baseline at the start of each campaign.

## Define success before selecting an implementation

Write the following as separate closed HOL4 goals. This is design notation.
Use explicit quantifiers for programs, inputs, states, schedules and traces.

1. **Artifact soundness.** If the verified checker accepts a source program,
   image, executable and certificate, every permitted machine execution
   refines a source execution for the same inputs and environment.
2. **Compiler correctness and coverage.** For every well-formed program in
   the full specified Shen language, prove compilation succeeds given
   adequate resources and every possible output satisfies artifact soundness
   or an equivalent direct implementation theorem. Enumerate language and
   primitive coverage. A validator that rejects every artifact cannot meet
   this goal. Prove the production compiler's coverage separately from any
   fallback. Include defined errors for invalid input.
3. **System correctness.** Starting at the actual loader entry with the
   pinned image and runtime bytes, establish the initial relation and
   preserve it through evaluation, allocation, compilation, installation,
   calls and return. Quantify over future generated functions. Discharge
   the compiler, runtime and bootstrap hypotheses used by earlier layers.
4. **Progress and resource adequacy.** Exhibit reachable initial states,
   prove the premises can hold together and derive sufficient resource bounds
   for terminating computations. For infinite runs state the continuing
   resource and fairness conditions. Rule out spurious faults, infinite
   internal stuttering and implementations that always abort.

For example, the central direction of refinement is

```text
∀ P input env image elf run.
  WellFormed P ∧ Permitted env ∧ BuiltFrom P image elf ∧
  RV64Run env input image elf run
  ⇒ ∃ src. ShenRun env input P src ∧ ObservationsAgree env run src
```

Define BuiltFrom independently of the conclusion. Specify what is hidden
as internal execution. Relate finite prefixes for safety and maximal runs
for termination and divergence. Preserve values, exceptions, left-to-right
effects, mutation and aliasing, lexical capture, I/O order and responses,
and exact numeric behavior including floating-point edge cases. Account
for resource failure separately from source exceptions. Specify the ISA,
memory model, OS, signals, scheduler, foreign calls and hardware assumptions.
Track missing features as open obligations. A theorem conditional on
unverified C helpers, a trusted frontend or an ideal loader is intermediate.

## What to reuse from Rattle

Study the pinned [backend](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend)
and its [function contract](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/function),
[executable theorem](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/linux/specs/Executable.antt)
and [independent recheck](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/recheck).
Adopt one implementation relation for all code generators, prove each
function against abstract callee contracts and discharge those contracts
at linking. Prove runtime and process composition once. Rattle starts at MIR
and targets static x86-64 Linux. Búri also owes source lowering and the
transition from writable data to executable RV64 instructions.

## Dependency order and ownership

Use isolated jj workspaces with one owner per file set. The integrator owns
shared signatures, queue and merge order. Each row needs an independent
reviewer who did not author the work. Parallelize rows as dependencies clear.

| ID | Owner | Depends on | Exit evidence |
|---|---|---|---|
| G0 | Inventory | Existing baseline | Reconciled source, compiled declarations, assumptions, dependencies and evidence kinds across the repository. Rebuild v0.21 twice, recapture witnesses and explain version deltas. |
| G1 | Semantics and review | G0 | Port definitions, typecheck every historical proposition, publish correspondence and independently approve total statement coverage. Record new native goals separately. |
| G2 | Migration and ANVIL | G1 | Reconstruct existing proofs in dependency order, replay independently and complete the migration cutover gates. |
| G3 | Source and bytecode | G1 | Prove parsing, expansion, type and primitive contracts, KLambda lowering, optimization, bytecode emission and exact image decoding for v0.21. |
| G4 | ISA and ABI | G1 | Select and pin a HOL4-checkable RV64GC model. Prove decoding, instruction steps, ABI, memory and executable loading for bytes from the target. |
| G5 | Runtime | G3 and G4 interfaces | Prove tagged values, closures, globals, allocation, GC roots and relocation, exceptions, primitive helpers, FFI boundaries and native stack discipline against actual implementations. |
| G6 | Native backends | G3 and G4 interfaces | Prove per-function implementation for a simple emitter and validate real production output against the same contract. Track compiler coverage independently. |
| G7 | Dynamic execution | G3–G6 | Prove code publication, cache synchronization, relocation, lifetime, invalidation, dynamic calls and interpreter/JIT transitions preserve the global invariant. |
| G8 | Composition and audit | G2–G7 | Derive the four release theorems, bind the bootstrap and executable, independently replay, run negative controls and enforce all gates in CI. |

**Hard gate.** Before G1 passes, allow inventory, environment setup, model
evaluation, interface design, definitions, typed goals and synthetic tooling
checks only. No substantive Búri proofs. Reject placeholder definitions,
cheats, new axioms and weakened statements. Escalate refuted historical
claims with a checked counterexample and retain the original obligation.
Do not count a replacement theorem as parity.

## First complete proof and expansion

After G1, use the existing arithmetic semantics to prove an interpreter-to-
bytes theorem over all expressions and inputs in the fragment. Include
encoding, entry state, output and return. Replay a real v0.21 capture against
the universal result and reject a changed instruction. Then add branches,
bindings, recursion, tail calls, higher-order application, exceptions,
mutable data, GC, dynamic compilation and the full Shen kernel. Report each
fragment's exact scope and remaining language coverage.

Prioritize the [known composition problem](SHEN-JIT.md) involving kernel
`thaw`, zero-argument dynamic application and `tail-call-value`. Exhibit a
real decoded image satisfying the combined store and code premises.
Preserve counterexamples to the old relation.

For G4 compare available HOL4, CakeML and Sail models against the emitted
instruction inventory, including compressed instructions, floating point,
atomics and instruction fetch after stores. Document gaps and prove any
model bridge. QEMU differential tests guide debugging.

For G6 relate registers, frame slots, heap ownership, continuations, control
flow and observable events at block boundaries. Validate actual emitted
bytes including branch targets, spills, slow paths, scalar vector operations
and helper calls. Prove recursive linking and mixed backend calls. A
baseline success cannot certify rejected production code.

For G7 keep a map of executable ranges, byte contents, versions and proved
entry contracts. Show that only validated versions are callable, old pointers
cannot reach reclaimed code and writes cannot silently change live code.
The current RWX arena makes this an explicit obligation. Either prove the
write discipline or change the runtime and requalify the new artifact.

## Automation, evidence and resumption

- Keep executable semantics, certificate generation and adapters in Shen.
  Use Tarver’s [CoST](https://shenlanguage.org/CoST.html) approach to
  typecheck proof plans in Shen. Have THORN try each minimal set of premises.
  Preserve its transcript separately from HOL4 reconstruction results.
  Extend pyrex41/ANVIL in its own repository. Start with typed terms and
  dependency graphs, then conditional rewriting, equality chains, induction,
  case splits and proof planning. Compare against native HOL4 tactics under
  equal budgets. Save failures and reusable lemmas.
- HOL4 reconstructs every inference from bounded inert data, checks the exact
  target and audits remaining hypotheses and dependencies. Replay on a clean
  machine without ANVIL or search caches. Shell and Python only orchestrate.
- Extend the [queue](../migration/queue.json) with G0–G8 and per-obligation
  records. Include stable ID, owner, reviewer, dependencies, source and goal
  digests, toolchain and artifact hashes, assumptions, evidence kind, status,
  replay command, logs, blocker and next action. Reopen downstream records
  after dependency changes. Keep universal proofs, ground derivations,
  empirical observations and unknowns distinct. Record unsupported, rejected
  and resource-exhausted outcomes separately.
- Mutate an opcode, branch displacement, image entry, GC root, helper ABI,
  code version, proof dependency and source premise. Require rejection at
  the intended boundary. Include positive controls and a non-vacuity audit.
- Run repository tests, conformance, migration checks and fresh proof replay
  on pinned environments. Preserve legacy checks until migration cutover.
  Update [STATUS](STATUS.md) whenever the proven boundary changes. Commit
  coherent milestones and publish a release manifest linking source, image,
  executable, generated-code evidence, theorem statements and assumptions.

Completion requires independent replay of G8 with every dependency closed,
a reviewed trust boundary and no unresolved in-scope obligations. A green
test suite, synthetic replay or verified fragment alone leaves the goal open.
