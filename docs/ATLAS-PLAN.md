# From executable specifications to verified execution

The first milestone now has a HOL4 proof. Run `make atlas-prove` to take the unchanged
[recursive expression specification](../atlas/examples/expression.atlas),
generate its program and prove in HOL4 that the emitted functions compute
the specified result for every integer input. This exercises recursion,
quotation, multiple definitions and installation order. The [affine replay](ATLAS.md)
already covers the simpler single-function case.

A4 and B3 now have [two replay paths](ATLAS.md). The next proof must
relate K14 reconstruction to the archived driver, transport the guarded
checker theorem (AtlasSound.serialized_sound) and carry residual semantics through
the emitted definitions. Keep these packages partial until that composition
works for arbitrary supported inputs.

The long-term claim quantifies over every permitted execution of the actual
production artifacts. Keep three questions separate throughout the project.

1. Does this exact artifact implement its specification?
2. Which specifications can the production generator handle, and does every
   possible output satisfy the contract under adequate resources?
3. Does the installed v0.21 system execute those bytes correctly, including
   errors, effects, resource exhaustion and divergence?

## First wave

Track progress in the [package queue](../migration/atlas.json).
B2 has an all-integer instance proof. A2–A4 have partial implementations
that support it. The [candidate checker](ATLAS.md#how-to-verify-another-bundle)
proves the source-to-row obligation separately for each program. General
derivation soundness remains open. A1, A5 and B1 passed [fresh replay](../migration/atlas-ci.json). The [joined theorem](../atlas/integration/checked-specialization.sml)
covers the formal online relation. Continue A2–A4 and the byte-level part of B3. Assign each package
one writer in an isolated workspace and a separate semantic reviewer. Agree
on types and statements before proof work. Apply [scoped G1](shen-jit/scoped-proofs.md)
to local production dependencies and retain global G1 for historical discharge.

| Package | Owner's scope | Acceptance test |
| --- | --- | --- |
| A1 | Replay engineer, [v18 targets](../atlas/manifest/v18/targets.json) | Rebuild the dependencies from source and audit all 32 exact conclusions in a fresh HOL process. Retain both original refutations and their corrected claims. Record any missing build inputs. |
| A2 | Source semantics, [Atlas data](../atlas/data.shen) | Decode the exact expression example into definitions and static data. Specify quote, call, binding and errors independently of the emitter. Reject malformed input and distinguish changed scope. |
| A3 | Target semantics, [KLambda parser](../hol4/buriKLParseScript.sml) | Parse the complete emitted byte stream, install every definition in order and call atlas.main. Reject extra forms and missing helpers. Test duplicate and reordered bindings against the specified installation semantics. |
| A4 | Certificate semantics, [Shen driver](../atlas/specialize.shen) | Specify the correspondence between the entry, rows, derivation, tape, row names and printed functions. Demonstrate that a valid derivation paired with unrelated emitted bytes cannot establish equivalence. |
| A5 | Replay infrastructure, [proof runner](../scripts/atlas-hol) | Run the affine proof and mutation checks in clean CI with pinned tools. Publish inputs, hashes, closed conclusions, assumptions and logs. Keep failures and timeouts visible. |

A2 and A3 should share a reviewed observation type. Neither should compute
its expected result by calling the other. A4 can define its contract while
A1 reconstructs the historical dependency graph.

## Join the proofs

| Package | Requires | Deliverable |
| --- | --- | --- |
| B1 | A1 and the native32 parent theories | Replay [all five source links](../atlas/source32/link.sml) through source_acceptance. Audit the precise installation and execution premises and provide witnesses. |
| B2 | A2, A3 | Prove the exact recursive example for all integers. Check normal termination, the empty observable trace and the explicit result. Mutate an operator and a reachable helper body. Require the original claim to fail. |
| B3 | A2, A3, A4, B1 | Prove a reusable implication from successful validation to equivalent observations for well-formed inputs. Bind the source, static datum, serialized certificate and full target bytes. Prove the premises hold on B2. |
| B4 | A5, B2, B3 | Replay in a new environment without previous theory objects or proof search. Compare conclusions, assumptions and dependencies. Publish a manifest for the exact bundle. |

Use Shen for executable semantics and certificate construction. ANVIL and
THORN may propose proofs. Require every inference to reconstruct in HOL4.
If a proof stalls, record its exact open proposition, dependencies, smallest
known counterexample or failed tactic, and replay command. Leave independent
packages runnable. Never use an outstanding obligation as an axiom.

## Beyond the example

- **Language coverage.** Extend the proof by construct, including higher-order
  calls, closures, exceptions, effects and numeric behavior. Replace example
  fuel bounds with a progress and resource argument. State admissibility and
  unsupported cases explicitly. General program equivalence is undecidable,
  so allow supplied invariants and proof certificates, and report unknown
  when automation cannot close a goal.
- **Production execution.** In parallel with A1–B4, continue the
  [RV64GC campaign](shen-jit/plan.md). Connect exact KLambda loading,
  compiler passes, image and emitted bytes to the runtime invariant,
  dynamic installation, garbage collection and bootstrap. Compose only
  after proving the two interfaces agree on values, state and observations.
- **Release qualification.** Track production obligations in the
  [campaign ledger](../migration/campaign.json). Require independent replay,
  non-vacuity, mutation tests, artifact identity and explicit environmental
  assumptions under [G0–G8](SHEN-JIT-GOAL.md). Preserve historical Rocq
  replay until the migration reaches independently checked parity.
