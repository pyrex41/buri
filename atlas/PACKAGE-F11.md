# Package F11 · What #27 actually requires

**26 of 32 frozen targets are proved.** [Manifest v11](manifest/v11/targets.json) changes one conclusion in #27 from closedEnv to closedBound, the graph judgment for certBound. The v10 statements and dependencies otherwise match exactly. The domain still says specWF. The manifest leaves specSrc, specDst and specGraph as placeholders. No fallback or change to the optimizer was made.

## The mistake in the plan

We changed certificate rules in response to examples while leaving the exact frontend unspecified. A sound certificate checker can still reject valid programs. More importantly, no sound checker should validate a lowering that changes closure allocation. We need one fixed source domain, one executable lowering per side and one proof that the driver relates them. Count progress by eliminated hypotheses on that proof.

## A one-function test that separates the claims

Consider main(s,x) returning the function a ↦ s. The original closure captures s. After specialization its body is a literal. Without a private slot it would have an empty environment.

[PolicyL](hol/PolicyLScript.sml) proves that the embedded onlineV3 main accepts this raw input for *any* policy datum and static value, preserves the policy in the exact output header and produces a one-row trace. The current specWF checks scope while ignoring whether the policy agrees with lexical captures.

[BoundaryL](hol/BoundaryLScript.sml) proves both outcomes for that exact family.

- **policyGapL** gives existence of issued checks, failure of closedBound and failure of EVERY alignedK for every issued list when the capturing lambda is tagged shared. The example lowerers implement this single occurrence with site 0. The more general noAlignmentL applies to any lowerers with the stated source and residual bodies.
- **policyFreshL** gives existence of aligned issued checks and graph closure with the private slot. correctedL covers every issued list for the indicated slot shape and any marker distinct from the binder. The test decoder distinguishes shared from non-shared tokens. Use the actual fresh token for the Shen instance.

This refutes the raw claim under the indicated policy-respecting lowering. It does not refute the claim for outputs of [alloc.source](v4/ir.shen). The live frontend classifies the example fresh. The [source](results/l/out/policy.core), [IR](results/l/out/policy.ir) and [KL](results/l/out/policy.kl) show the disappearing capture and the emitted slot.

## Results for arbitrary worklists

[LinksL](hol/LinksLScript.sml) breaks the proof into reusable steps.

| Theorem | Scope |
| --- | --- |
| completeL, exactL, reduceL | Every well-formed online run. Key lookup selects the exact emitted body. Row alignment is equivalent to lowering that body under the actual formals and key. |
| retainedL, routingL, keptL | Recover the scan before pruning, resolve the called key, and prove that pruning literal columns preserves every variable used by the emitted argument list. |
| generationL | Induction on proofK for variables, literals, static and dynamic branches, perform, named calls and argument lists. The linked tables may also contain other forms. |
| oneRowL, remainingL | For arbitrary source and residual lowerers, proving alignment on the entire issued list is equivalent to proving it on the rows outside readyL. A ready row has the grammar above and both lowerers agree with emitL on its bodies. |
| alignmentL, closedL | For every specWF program in programL and every online execution, derive alignment for every issued list, and existence of a list with local validity, closure, unique targets, resolved sites and entry. Mutual recursion and effects are allowed. |

The filter in remainingL is a logical equivalence. It never removes runtime code or drops an obligation without proof. emitL is specified on the supported forms. HOL pattern completion outside those forms supplies no correctness claim. This release does not prove arbitrary primitive operations, indirect applications or closure bodies.

## A fixed route to the frontend theorem

1. **Define the boundary.** Bind specSrc, specDst and specGraph to concrete functions. Keep the raw counterexample as a negative test. If the theorem covers frontend outputs, state that domain explicitly and prove that every accepted source reaches it. A different option is to reject malformed allocation headers at the raw boundary. Either decision changes the current contract.
2. **Prove lexical classification.** Relate alloc.walk to free variables, closed-site lifting and original paths. Show marker freshness under shadowing and source-to-residual site correspondence. Derive these facts from the frontend, without asking the caller to provide a certificate.
3. **Complete expression induction.** Extend the fixed lowerers and generationL for lambdas, primitive folds and projections, sequencing and indirect application. Prove selected literal computations by probeE and residual view claims by inferBoundK. Reuse routingL for calls inside these bodies.
4. **Close the worklist.** Use reduceL and remainingL to discharge every remaining issued row, then graphK and the structural driver theorems. Audit the final conclusion against the agreed statement. No assumptions of alignment, semantic equivalence or successful certificate checking may remain.

The source-domain decision comes first. Adding another checker rule cannot resolve the false shared annotation.

## Reproduction

Use ./verify-f11 for archived replay, ./contracts-live for Shen and ./package-f11-check for the HOL chain with the existing prerequisites. The new [live tests](contracts/boundary.shen) check allocation identity and a mutually recursive branch with effectful output. Both compare generated compiler output against direct specialization. The [live log](results/l/live.log) covers 63 bundles, 10,467 paired rows and 18,710 dispatch claims. The [audit](results/l/audit.log) distinguishes exact target conclusions and supporting HOL theorems. The embedded online driver and live regressions leave runtime correspondence outside this proof.
