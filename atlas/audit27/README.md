# Target 27 proof audit

The kernel checked an implication. Its premise is the conjunction of 13 universally closed goals. Its conclusion is exactly #27 of manifest v14. All 13 remain open. This is a sufficient list for this proof strategy. It does not establish necessity, independence, or an estimate of research time. No other public target is discharged.

## Reproduce

From the Atlas root with the F14 theories built, run `./audit27/run`. For a fresh HOL setup first follow PACKAGE-F14.md and run `./package-f14-check`. The audit reads the checked manifest export, loads EscapeO and LiveO, and uses the existing onlineV3 program and apaths. It runs the proof tactic once to extract goals, then again under the explicit conjunction. It checks the resulting theorem for no hypotheses, a clean tag and alpha-equivalence of the conclusion to target 27. It compares the reconstructed obligations with obligations-27.json. To deliberately refresh that snapshot use `./audit27/run --record`. The terminal transcript is in hol/build/audit27.log. The displayed formulas in JSON use HOL pretty printing. The SML replay reconstructs the typed terms directly.

Run `JIT_ROOT=/path/to/shen-jit python3 audit27/live.py` and `JIT_ROOT=/path/to/shen-jit ./contracts-live` for live checks. The exported definitions in results/registered.kl are a transcript of Shen ps, analogous to the approach in buri's encoder export. Generated variable numbers may change. This is neither a verified importer nor a general frontend theorem.

## Where the work went

1. root.sml uses publicWFO, publicIssueO, publicCloseO and reduceL. It derives the checkedM policy and scopedI conditions from the public input, then reduces alignment to simultaneous expression and argument lowering.
2. tail.sml applies proofK_strongind. The argument case carries a second conclusion indexed by any literal-only pruning list. In the dropped-head case the tail starts at the same destination path. In the retained case it starts at the next path. This closes the named-call case using routingL, including recursive edges.
3. Both allocation cases close under the child hypothesis. uses27 proves that the source reader and occursM agree on scoped syntax. liftO handles the fresh marker and sharedBodyN handles closed bodies. This covers the lambda step at arbitrary depth. A primitive inside that lambda still needs the primitive case.
4. prim.sml handles unchanged outputs for all 13 legal operator tags. invert.sml uses the unfolding machinery from hol/InvertScript.sml. rules.sml inverts the actual embedded driver to eliminate impossible changed results, including apply, then and simple-error. report.sml reconstructs the implication from all remaining leaves. No proof holes or runtime filters are used.

## What to prove next

| Family | IDs | Required evidence |
|---|---|---|
| Literal unary | fold-19, fold-20, fold-37, fold-58 | hd, tl, cons?, number? produce the quoted result under every scoped source environment |
| Literal binary | fold-7, fold-16, fold-17, fold-29, fold-62, fold-63 | cons, <, =, +, -, * agree with probeE including the driver's arithmetic guards |
| Known shape | view-19, view-20, view-37 | Derive lowerK for changed hd, tl and cons? on a view, including branch selection, materialization and nested projection |

Start with fold-19 on a selected false branch. The helper one might try first is false. The kernel-checked probeGap27 shows that lowerK alone permits a derivation for an if with a false guard, selecting a literal 1 from the true arm while probeE computes 2. The rule has separate pick and flag parameters. Actual proofK generation pairs them correctly. This is a counterexample to the shortcut only. It does not exhibit an incorrect driver execution or refute certBound.

Prove that a **generated** quote entails the corresponding probeE result using proofK and its actual guard choices. The ten fold goals keep proofK, the primitive execution and the scoped child derivation. Use the result for both unary and binary folds. For the three view goals derive the origin of a generated view from lookup, selected branches and chained hd/tl projections. Establish reachability of the raw argument when a projection erases it. Then use material and inferBoundK on that provenance. The current audit provides no evidence that a driver rewrite or certificate migration is required.

## Boundary and tests

The 49 generated programs compare direct Shen execution and specialized execution at static input 7 and dynamic values 0, 2 and 19. They cover the ten operations, three view operations, nested projection, pruning before a fresh lambda, shared helper padding and shadowing. The independent validator checks generated artifacts and the row checker checks pairing and edge claims. The finite comparisons did not expose a discrepancy. They do not test arbitrary effects, divergence or resource limits. The full existing projection suite also passed.

The public target starts at publicO on parsed definitions and ends at linkO. Reading registered KLambda and proving it implements publicO, establishing emitted code correspondence, and resolving the raw domains of #28 and #29 are separate work. Closing these 13 goals would establish the modeled #27. It would not close those other boundaries.
