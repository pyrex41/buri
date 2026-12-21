# Package F10 · Expression lowering and projected arguments

[Manifest v10](manifest/v10/targets.json) freezes all 32 statements and their bindings exactly as in v9. There are 26 proved and six open. The [HOL4 audit](results/k/kernel.log) includes the counterexample, the simultaneous induction and a complete issuance proof for its repair. The final theory was evaluated directly in HOL4 against compiled dependencies in the audit session. The preceding theory builds are in [build.log](results/k/build.log).

## Why the requested discharge fails

For each datum s, [ProjectK](hol/ProjectKScript.sml) runs the embedded onlineV3 main on this source family. The static datum also appears inside a quoted singleton in the source.

```
main(s,x)       = relay(cons(cons(s,x),x),x)
relay(a,x)      = pick(cons(hd(a),perform(x)),hd(quote([s])))
pick(y,unused)  = hd(hd(y))
```

[The Shen regression](contracts/projected.shen) instantiates s with 40. The [residual IR](results/k/out/projected.ir) carries a view on hd(a). Direct lowering erases that annotation. The old checker recovers a variable's value but loses the pair constraint at hd. Its call obligation then admits the spurious argument Cell Nil Nil. The picker cannot compute the required double head on that argument. This is a completeness failure in the checker. It gives no execution that returns the wrong result.

[RejectK.gapK](hol/RejectKScript.sml) eliminates every old certificate rule for the relay. [RefuteK](hol/RefuteKScript.sml) proves the table correspondence and the following facts.

- impossibleK covers any link with the indicated two function lookups, including relabeling.
- no_dischargeK proves well-formedness, exact output and trace, existence of issued checks, and failure of EVERY (localJ k) for **every** such list on the direct link. No choice of proof search fixes this.
- The frozen statement leaves the expression lowerers unspecified. This refutes its direct interpretation. It does not quantify over every possible alternative lowering.

## What the new proof establishes

[BoundsK](hol/BoundsKScript.sml) propagates pair and exact-cell information through hd and tl. bound_soundK covers every successful expression evaluation. It never runs an effect to guess its result. [ContextualK](hol/ContextualKScript.sml) embeds the prior rules and proves guardedness and client replay for the extended checker.

[LowerK](hol/LowerKScript.sml) has 13 structural rules. [SimultaneousK](hol/SimultaneousKScript.sml) proves predicate satisfaction and shape information together in expression and argument-list modes. The induction uses lexical scope, capture visibility, a pure evaluation witness for folds, and alignment of projected views and call targets. dischargeK takes EVERY alignedK to EVERY localK. graphK composes that result with the issued rows. Neither theorem assumes the local predicates hold.

[ChecksK](hol/ChecksKScript.sml) inverts actual issued predicates. The picker uses the folding case of the induction. The main and relay rows are discharged directly by replaying variable and primitive computations, using determinism and proving the call obligations. allRowsK covers **every** issued list for this family. issuedClosureK includes existence, all local checks, graph closure, unique targets, sites and entry for arbitrary s. [RecoverK.replayK](hol/RecoverKScript.sml) gives client replay for arbitrary dynamic input and related worlds. No specialization fallback or optimizer change was added.

## Remaining proof obligation

Fix the executable source and residual lowerers. Derive alignment for each issued row from the driver's derivation, including scope under binders, fold evaluation, preservation of projected shapes and the use of retained variables after pruning. Compose with graphK. The two direct call proofs above establish local satisfaction on the family only. The universal proof must cover arbitrary calls and closures. Using closedBound for #27 would require an explicit statement change. v10 does not make that change.

## Reproduction

Run `./verify-f10` for the archived checks, `./contracts-live` for Shen and `./package-f10-check` to rebuild and audit the HOL chain with the existing project prerequisites. The live regression compares the generated compiler's output with direct specialization, then checks two residual executions including effect order. [Live results](results/k/live.log) cover 59 bundles, 10,270 paired rows and 18,366 dispatch claims. The embedded driver theorem and live tests do not establish full Shen runtime correspondence.
