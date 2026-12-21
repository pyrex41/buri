# Package E · Driving and derivation generation

The [v5 manifest](manifest/v5/targets.json) binds targets 19–23 to HOL4 theories. The audit compares parsed conclusions up to alpha equivalence, checks hypotheses and theorem provenance, and retains all 32 v4 statements and dependency lists. There are 23 proved statements and nine open.

## What the local proofs cover

[LocalE](hol/LocalEScript.sml) defines the observation relation used by 19–22. It accounts for related heaps, faults and events, allows clock costs to differ, and covers finite subsequent client interactions. The local proofs assume a closed contract graph and certificates for the relevant children. They derive soundness of the enclosing transformation.

| Target | Proof and obligations |
| --- | --- |
| 19 primitive_driving_sound | [ChoiceE](hol/ChoiceEScript.sml) evaluates successful pure static probes. Unresolved operations retain their primitive and transform the operand. Effectful operations and failed computations cannot be erased by a successful probe. |
| 20 branch_driving_sound | A known guard needs only the chosen arm's certificate. A dynamic test requires the guard and both arms. |
| 21 inline_driving_sound | [CallE](hol/CallEScript.sml) packs retained arguments in order under one strict local binding. The body must be certified for every fitting vector in that environment. This rule does not assume equivalence of the call itself. |
| 22 fold_driving_sound | Lookup uses the function and the full pattern key. The residual definition must have the pruned arity and the graph must support the corresponding recursive edge for every fitting vector. |

[ExampleE](hol/ExampleEScript.sml) checks a call with one static argument and two events of arbitrary payloads. Both transformations preserve the two events in order. Repeating an event changes the observation. The theory also checks missing and incorrect fold targets, effectful guards and illegal omission.

## What the driver generates

[DriveE](hol/DriveEScript.sml) proves target 23 for every well-formed source, matching function body, realizable pattern vector of the correct arity and legal history. These hypotheses require no successful drive, witness, closed graph or checker acceptance. The proof covers one row at a time.

1. [ScopeE](hol/ScopeEScript.sml) derives the syntax invariant from source scope. [TotalE](hol/generated-e/TotalEScript.sml) constructs evidence by simultaneous induction over expressions and argument lists. The build regenerates the scripts for the allocation-aware onlineV3 program from earlier proof templates.
2. [RulesE](hol/generated-e/RulesEScript.sml) defines the structural judgment independently of a successful drive. Its replay theorem recovers the actual embedded execution. The logical readout uses HOL choice, with drive_exactE characterizing it in terms of execution.
3. [ColumnsE](hol/ColumnsEScript.sml) proves that dispatch omits only matching quotations from already driven operands. The ordered-run proof compares the residual argument sequence before and after pruning, including faults and events.
4. generatedE preserves the same history in the derivation, reuses source-site inversion, and recovers ordered outgoing edges with duplicates. Collection works with an arbitrary pending tail.

The live driver uses dispatch edges. Strict local inlining is a proved IR rule and is not enabled as a separate live optimization. Row generation supplies structural evidence. The remaining bridge to target 27 must establish the child and body contracts across the linked source and residual programs, then close the recursive graph. Targets 24–26 address whole-driver productivity, frontier coverage and the worklist invariant. Targets 28–32 cover unconditional issuance, universal correctness and the three projection corollaries.

## Reproduction

Run `./verify-e` for archived checks and generated-script comparisons. Run `./package-e-check` for the full proof chain with the project toolchain. With the preceding theories already built, run the following from the project root.

```sh
./hol/package-e-run
./hol/package-e-audit
./hol/package-e-mutation
./contracts-proofs
./contracts-live
```

[Recorded results](results/e/) include the ten-theory rebuild against cached prerequisites, audit, positive control, rejection of dropped arguments and swapped evidence, and the live projection comparisons. The live tests check byte equality on the fixtures. No fallback was added.
