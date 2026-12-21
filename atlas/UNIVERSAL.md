# Earlier universal binding proof and historical counterexample

[SHARING.md](SHARING.md) describes the current implementation. The counterexample here runs on the former frontend, retained as n.core-source. The current n.source adds a sharing pass.

HOL4 proves an all-program result for a conservative static binder. HOL4 also proves a counterexample to the corresponding unconditional claim for Atlas's online optimizer. The existing 21 Atlas pipeline theorems still hold. Keep their certificate checks enabled.

## Reproduce

Run these commands from the Atlas root with Holmake and hol on PATH. Set JIT_ROOT to a built shen-jit checkout as described in README.md.

```sh
./verify
./universal-check
```

The second command uses the existing Bridge theory or bootstraps it with ./clock-check. Run ./clock-check first after changing the online program or any imported bridge inputs. The command regenerates the example values, runs the online generator, rebuilds the data-dependent proofs and audits them in a new HOL process. The success marker is `UNIVERSAL AUDIT PASS`. The audit universally generalizes schematic variables, checks hypothesis lists and dependency tags, and rejects local axioms. For the separate 21-member proof replay see [PIPELINE.md](PIPELINE.md).

## Why the optimizing theorem fails

The following is an accepted two-function program.

```shen
[[main [s x] [= [call mark [q 1]] [call mark [q 2]]]]
 [mark [v] [lambda z z]]]
```

The heap model gives a closed lambda a stable identity derived from its source site. Both calls return site 0. With static input 7, the online compiler makes separate definitions for the two known arguments. Each now has its own lambda. The residual compares sites 0 and 1. At dynamic input 0 the original completes with true and the residual cannot complete with true, at any depth.

[BoundaryScript.sml](hol/BoundaryScript.sml) proves `online_counterexample` using the same `builds` and `pipeline` predicates as the shipped releases. The proof includes frontend acceptance, F3 execution at generator entry 1688, F2 execution at compiler entry 92, linking and decoding, ordered F1 labels, and the failed semantic comparison at entry 2. [Split.sml](hol/Split.sml) also checks direct online specialization. The example's 93 compiler equations certify the compiler against running the specializer. A compiler can faithfully implement an incorrect specialization.

The former structural validator accepted the three F1 equations. [check.py](proof/check.py) now rejects a second emission of one closed source lambda. It tracks occurrences within the parsed tree. Two locations with identical spelling remain legal. The guard is conservative, may reject unobservable duplication and does not establish preservation of every kind of closure identity. It runs during validation. Direct calls to nova.gen and the resulting compiler can still produce this candidate.

## Frontend and generation theorems

| Theorem | Scope |
| --- | --- |
| CoreRead.read_pack, table_read | Encoding and independently reading any core expression or function table recovers the input, including quoted data, argument spines and lambdas before numbering. |
| Front.frontend | Every program accepted by the HOL model of n.core-source unpacks to exactly the expanded and pinned table. Lookup of binary main succeeds after labeling. |
| Lexical.pin_free, Sites.ordered_table | Pinning preserves free-variable membership. The loader numbers sites consecutively in preorder. |
| Depth.deepen, deterministic | Adding depth preserves every completed status and entire world. Two successful depth choices cannot disagree on the observation. |
| Front.universal_source | For every admitted parsed program, static and dynamic data and initial world, the binder's generator and compiler return exact artifacts at depth 27 or greater. The residual and source have the same completed observations in both directions. |
| Universal.universal_clients | After the dispatch depth adjustment, arbitrary adaptive continuation clients see the same history and final world, including re-entry into returned closures. |
| Live.live_artifacts, live_capture | The live Shen examples match the HOL binder, generator, compiler, residual and a frontend probe with let, list construction, projection and an escaping capture. |

The input boundary is parsed Nova syntax with interned symbols. [FrontScript.sml](hol/FrontScript.sml) uses Local for let, View for ls and Edge for selectors. Its acceptance test checks expanded shape, scope, uniqueness and arities. It takes the pinned program as the source semantics. The theorem does not establish operational equivalence before and after pinning, verify arbitrary text parsing or interning, or derive these HOL equations by executing the implementation of base/syntax.shen. Quote payloads range over machine data. The live checks cover individual examples.

[UniversalScript.sml](hol/UniversalScript.sml) implements static argument binding as a Nova program. It produces a unary entry that calls the unchanged binary main with the quoted static datum and the dynamic argument. Keeping the original table preserves recursive calls and site identities. Self-application generates the binder's generator and compiler. This is a conservative reference implementation with a dispatch cost. It performs no driving, generalization or folding and does not replace the production optimizer. The 27 bound measures evaluator nesting depth, not time or allocation. One extra level suffices for dispatch once the argument spine fits. Depth.completion covers shallower completions too.

## Runtime handoff

In this run the live JIT printed `EQUAL false false` for the direct and optimized calls and `SAFE true` for the binder wrapper. SAFE is the probe label, with true denoting the equality result. The model gives true, false, true respectively. The v0.21 lowering rules explain the observed copying during inlining. The kernel counterexample concerns the specified heap semantics. Compare [before.kl](proof/split/before.kl), [split.kl](proof/split/split.kl) and [res.kl](proof/split/res.kl) when reconciling the closure allocation rule with buri. This release makes no runtime correspondence claim.

The new sharing pass retains one definition across these keys. The existing site-number model also requires a relation between source and target identities if sites are reordered. Simply identifying equal lambda text merges unrelated closures.
