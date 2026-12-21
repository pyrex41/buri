# F13 · What prevents the universal theorem

**The raw contract is false for a faithful shared lowering.** The public source contract remains open. All 32 v12 target records are unchanged. No fallback, certificate migration, driver patch or exception for the tests was introduced.

## The separating example

The public input is `[[main [s x] [lambda a s]]]`. It captures s. At static input 40 the optimized body returns 40 regardless of a. The source allocates a fresh function on each invocation. Here is the difference between two calls to the emitted program.

| Route | Header policy | Same closure? |
|---|---|---|
| Pass the source through alloc.source | fresh | No |
| Supply the raw body [closure shared a s] directly | shared | Yes |

The second row deliberately bypasses classification. The issue is the scope of the formal statement. The closure clause of scopedI accepts an arbitrary policy p. That lets the bad row satisfy specWF. The optimization removes the last captured variable. A linker honoring shared then emits a closed lambda whose repeated results alias. See results/n/counter-good.rows and counter-bad.rows. Both retain the same path.

InvariantN.refuteRaw27N formally negates the universal raw graph claim for **every** pair of source and destination links satisfying shapesL on this witness. That premise fixes their behavior only for the example. This is not a refutation for arbitrary uninterpreted manifest placeholders. InvariantN.impossibleImageN proves that no accepted normalized program emits this table through the modeled frontend with injective generated names and distinct policy tags.

**Decision recorded here:** keep the existing raw target frozen and report this obstruction. The end-user theorem should quantify over the public input and derive the classified table by execution. Require lexical validity on source syntax, never assume the output passes a checker. A second, separate claim can cover untrusted raw inputs if the raw API validates or rejects inconsistent policies. Neither change is silently incorporated in v13.

## What the proofs establish

* ProvenanceN strengthens the path scan to collect (path, policy) pairs. The proof inverts evaluation of onlineV3 through primitive simplification, argument traversal, generalization, folding, branching, effect handlers, selection and worklist execution. originPolicyN proves that each live pair in any zipped output row occurs in the source function selected by the key and that its registry index exists and is in bounds. The premise is wfTableI plus a successful specOnline run. This also explains why the wrong input cannot be rescued by provenance alone. Its wrong tag is faithfully propagated.
* InvariantN.noNewUsesN proves free-name inclusion by induction on all lowerK rules. sharedFromScanN derives the shared rule from a scoped source scan and child lowering. It discharges residual closedness without assuming that result for the enclosing lambda.
* DriverInvariant extends specInv with obligations for completed keys. The final link and checks are proof parameters. initialN, preserveN, traverseN and extractN establish the worklist argument. frontierN proves that fundamentalN is equivalent to universal row alignment on a completed zipped run. closeN consumes that premise. It is still necessary to establish fundamentalN from the legal source and the actual link.
* generatedShapeN derives the residual from the proofK derivation of an effectful maker with distinct binder names and arbitrary static datum. The proof evaluates variable lookup, addition and sequencing rules. drivenCounterN shows typed lowering through the private marker. alignedCounterN discharges alignment for a matching issued maker row given source and destination link equations. It does not certify the surrounding main row or arbitrary higher-order bodies.

## Reproduce

The two new HOL theories are hol/InvariantNScript.sml and hol/ProvenanceNScript.sml. The latter adapts the repository's existing Invert, Lexical and GatherI inductions. With prior dependencies built, run `./hol/package-f13-run` then `./hol/package-f13-audit`. A full chain starts with `./package-f13-check`. Run `./verify-f13` for archived checks. The ledger extracts declarations from both scripts and separately records the interpretation of their premises. Its source pins cover the checked-in HOL scripts and executable Shen inputs. They do not freeze the external runtime. specObsEq and other pending interfaces still need definitions.

Set JIT_ROOT to the shen-jit tree and ANVIL to the anvil executable. Run `./frontend-live`, `./counter-live`, `./contracts-live` and `./contracts-proofs`. The counter uses the archived generator. The full live suite regenerates projections and checks byte agreement. The counter's two specialization keys supply 40 and 5. The test calls escaped closures with 2, 3, 4, checks 42, 8, 44 and records effects in reverse list order as 4, 3, 2. It checks both a retained alias and distinct fresh results.
