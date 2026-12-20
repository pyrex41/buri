# From the current HOL4 model to executing Shen-JIT v0.21 on RV64GC

**Start with JitLowerRel.** It is the only ready translation in the historical
JIT graph at `6537bcf9`. Eleven modules list it as their only missing dependency.
In parallel, build a separate v0.21 specification for dynamic dispatch and
collect the exact RV64 bytes that implement it.

The finish line is a set of independently replayable HOL4 theorems covering
every permitted execution of the production compiler, executable, runtime,
bootstrap and dynamically generated native code for the full Shen language.
Use the [goal invocation](../SHEN-JIT-GOAL.md) to resume. The
[architecture](../SHEN-MACHINE-CODE.md) and [migration contract](../HOL4-MIGRATION.md)
define the scope of G0–G8.

## Baseline and evidence limits

The starting revision is [6537bcf9](https://github.com/pyrex41/buri/commit/6537bcf9c1d9c2ed2191c9c6fbb9ea1d3d835cce).
Use the [release lock](../../ports/shen-jit/v021.lock.json) for Shen-JIT
`264d552e81bbd81e7005620435379cd84c62cadd`, Shen kernel 43.9 and the
`riscv64-linux-musl-static-arena` artifacts.

| Scope | Starting evidence | Still open |
|---|---|---|
| Historical JIT graph | 64 compiled modules, 1,664 obligations, 118 typed statements in 33 review packets | 1,546 statements in 402 translation packets, semantic approval and proofs |
| Full historical migration, including the JIT graph | 1,020 of 4,327 statements typed | 3,307 translations and independent parity review before proof dispatch |
| Production artifacts | 149 RV64 primitive records, 16,435 image slot units and a trace with 41,518 symbolic primitive calls checked | Relocation, execution and semantic correctness |
| Dynamic dispatch | Seven HOL4 ground comparisons and matching host and QEMU probe results | Reachable machine states, executed byte identity and universal simulation |

The counts overlap. Never add the two inventories. The historical register
machine follows Shen-JIT 0.6 at `934cfa5`. Keep its claims versioned. Every
transfer to v0.21 needs an explicit correspondence theorem or a replacement
specification. Keep Chez, SBCL and other ports in the repository-wide
migration backlog. They are outside the 64-module JIT graph. Schedule their
remaining parity work separately from production waves.

## Resume and dispatch

Run from a fixed revision. Save the commit, toolchain locks, packet index and
archive digests with the wave. Regenerate counts after every merge.

```sh
make check-work check-packages
python3 scripts/hol-queue.py --jit
python3 scripts/proof-package.py list --jit --stage translate
run=$(git rev-parse --short=12 HEAD)-$(date -u +%Y%m%dT%H%M%SZ)
python3 scripts/proof-package.py bundle --jit "_build/jit-$run"
```

The bundle includes waiting work. Inspect the module queue before assigning
anything. A definitions-only dependency can have no theorem ZIP. Give that
module an explicit owner and a build check in the ledger.

### First wave

| Owner | Write set and deliverable | Acceptance test |
|---|---|---|
| Historical semantics | New `hol4/buriJitLowerRelScript.sml` from [JitLowerRel.v](../../rocq/JitLowerRel.v) | Clean HOL4 elaboration of the value relation, primitive guards, slots, destinations, calls and mutually recursive compilation rules through `CompFn` |
| Independent reader | Source-to-HOL correspondence notes for each constructor and premise | Check register and label bounds, environment shadowing, equality safety, tail position, constant indices and unsupported forms. Report any missing case by name |
| Production dispatch | Separate v0.21 entry, mutable cell, sealed slot and invalidation obligations | Preserve the historical counterexample and reproduce both branch outcomes on the locked ELF |
| Artifact capture | Reproducible build and capture manifest | Two clean builds, hashes of source, ELF, image, stage-0 output and installed code, with every difference explained |
| ISA and runtime | Inventory actual emitted opcodes, ABI boundaries and runtime helper calls | Map captured bytes to code addresses, relocations, register roles and publication events. Mark unsupported instructions explicitly |
| Integrator | Module manifest, queue, term fingerprints, Make target and campaign snapshot | Fresh rebuild and separate review before unblocking dependents. Record zero historical goals for a definitions-only port |

Keep G1 closed during this work. Do not invent a theorem for a module to
make it schedulable. Independent production work can proceed on statements,
captures and counterexample tests while historical translation continues.

### Next wave of ten

Once the integrated graph confirms eligibility, start with `JitLowerCheck`,
`JitLowerKont`, `JitLowerPrim` and the seven `JitEmitRule` modules for
App, Clo, DoFold, Eq, Prim, Store and Trap. Queue `JitEmitNestTest` for
the next free slot. Recompute the graph if any prerequisites change.

Use up to ten concurrent assignments in isolated jj workspaces. Give each
worker one ZIP of one to four goals or one shared definition task, exclusive
paths, a time and token limit, and a named independent reviewer. When a
module spans multiple packets, one owner integrates the theory. Start bounded
tasks on Luna and use Astra Low for repairs and independent review. Skip Sol.
At budget exhaustion, save the exact residual goal, attempted tactics,
dependencies and reproducer, then release the slot. Never accept a placeholder.

Use the [packet contract](../../migration/PACKAGES.md) for returns. Only the
integrator updates [the queue](../../migration/queue.json), term hashes and
[the campaign ledger](../../migration/campaign.json). Check the returned
binding, inspect the diff, replay trusted local inputs, run regression tests
and commit coherent milestones. Preserve blockers and counterexamples across
restarts. A source comparison cannot authorize proof discharge.

## First production case to follow from source to bytes

Use [the entry probe](../../tests/shen-jit/entry-v021.shen) and the
[guard model](../../hol4/buriJitEntry021Script.sml). Supply a checkout
containing the locked commit and the exact ELF from the release lock.

```sh
make hol-jit-bytecode hol-jit-entry021 SHEN_JIT_REPO="$repo"
make hol-rv64-slots check-stage0-primitives SHEN_JIT_REPO="$repo" RV64_ELF="$elf"
make check-jit-entry-rv64 SHEN_JIT_REPO="$repo" RV64_ELF="$elf"
```

The stage-0 check needs one matching capture, selectable via
`STAGE0_CAPTURE`. The probe defaults to qemu-riscv64. Set `RV64_RUNNER` to
a wrapper path or the empty string for native RV64.

1. Preserve the discrepancy. An ordinary binary closure without an alternate
   entry jumps in the historical model. For count two it falls through under
   the v0.21 guard. The probe returned 41 for that closure and 73 for the unary
   and non-procedure controls. The same dynamic caller returned 9 before
   redefinition and 5 after.
2. Model the actual tag, header, foreign arity, full packed arity comparison
   and high-half comparison. Prove loader constraints separately. Determine
   which counts and alternate entries can occur at each entry point.
3. Follow the source caller through lowering, bytecode installation, closure
   allocation and executable publication. Capture the installed instruction
   bytes, target addresses and executed PCs for both paths. Record whether
   code was reused, regenerated or invalidated after redefinition.
4. State a simulation relating the Shen environment and continuation to the
   actual heap, slots, registers and stack. Establish nonempty premises and
   reachable witnesses. After G1, prove the guard and both continuations in
   HOL4, including failures. Mutate the count, header, branch displacement
   and binding generation. Require the corresponding check to reject each
   invalid artifact or exhibit the changed behavior.

Repeat this procedure for dynamic apply, thaw, tail-call-value, exceptions,
format-8 float loads and stores, and GC across mixed-mode calls. A passing
probe provides empirical evidence only. Keep defects in the pinned release
distinct from any separately authorized and requalified fix.

## Gates and completion tests

| Gate | Required result before closing |
|---|---|
| G0 — inventory | Reconcile source declarations, dependencies, assumptions, counterexamples, captures and version deltas. Rebuild and independently reproduce the release artifacts or document the exact unresolved difference. |
| G1 — semantics | Machine-check every historical statement and register additional production obligations separately. Independently approve exact quantification, hypotheses, observations and coverage. Check inconsistent premises and vacuity. Open solve dispatch only through a reviewed scheduler change. |
| G2 — proof assistant and parity | Author typed CoST plans in Shen. Use ANVIL for discovery and THORN for bounded search. Regression-test nested search, substitutions, induction, rewriting, arithmetic, words and simulations. Reconstruct each certificate in HOL4 against its exact conclusion, premises and dependencies. Resolve every historical obligation or preserve its counterexample with reviewed disposition. Retire Rocq only after independent parity. |
| G3 — production compiler | Bind parsing, expansion, typing, KLambda transformations, closure conversion, lowering, optimization, bytecode and image decoding to the actual v0.21 implementations. Prove evaluation order, lexical scope, numeric behavior and effects through each stage. |
| G4 — RV64GC | Pin and assess HOL4, Sail and CakeML models. Cover instruction decoding, floating point, memory, ABI, ELF loading, relocations and every used extension. Publish the hardware and OS assumptions. |
| G5 — runtime | Prove preservation of a global invariant across tagged objects, roots, allocation, GC, relocation, exceptions, helpers, foreign calls, stack and resource exhaustion. |
| G6 — native backend | Use Rattle-style per-function simulations with a common implementation contract for the verified baseline compiler and production translation validator. Prove validation soundness over actual bytes and total production coverage separately, including spills, branches, calls and slow paths. |
| G7 — dynamic execution | Establish executable permissions, instruction-cache synchronization, code lifetime, invalidation, recursion and interpreter/native transitions. Exclude execution of stale or unpublished code. |
| G8 — composition and qualification | Connect the actual entry point, kernel, image generation, bootstrap and self-compilation. Independently replay from fresh HOL4 environments without search tools or cached theories. Run adversarial review, mutations, assumption audits and reproducible CI. |

After G1, run G2, G3 and G4 concurrently. G5 and G6 depend on G3 and G4.
G7 requires both. G8 requires G2 and G7.

## Release decision

Publish a machine-readable proof manifest and a human-readable report.
Bind theorem names, exact statements, assumptions and dependency hashes to
the source revision, compiler, runtime, image, executable and generated code.
Require four separately replayable results.

- **Artifact soundness.** Every accepted byte sequence implements its specified semantics.
- **Compiler coverage.** Every supported well-formed Shen program compiles with adequate resources and every possible production output satisfies the contract. Account for the whole language.
- **Whole-system correctness.** Every permitted execution from the actual entry point preserves observable behavior, values, exceptions, effects, scope, order and memory safety.
- **Progress and resources.** Prove progress, adequacy, defined exhaustion, termination and divergence correspondence under explicit environmental assumptions.

Keep conditional theorems, universal theorems, ground derivations, empirical
runs, counterexamples and unknowns separate. A verified subset, fallback
compiler or validator that rejects production outputs leaves the campaign open.
