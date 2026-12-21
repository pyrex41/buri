# Package F9 · Contextual calls and total graph coverage

The [v9 manifest](manifest/v9/targets.json) changes the closure predicate of #27 from closedPlus to closedEnv. All other statements are frozen. The status remains 26 of 32. The current result covers the embedded onlineV3 driver. Translation of the entire Shen runtime is outside this result.

## What changed

[WitnessJ](hol/WitnessJScript.sml) proves recoveredJ for the exact same three-function graph that BlockH.blockedH rejected. The two judgments coexist. In the relay, the variable is bound to a pair whose head is the static datum. The contextual rule keeps that fact even when the view disappears from the emitted expression. It also accounts for the omitted pure projection and the retained effect. replayJ proves equal replay for every dynamic input and finite client dialogue from related worlds, for each member of the symbolic source family. No change to Shen specialization, fallback or execution is involved.

[ContextualJ](hol/ContextualJScript.sml) extends certPlus. The extra rule uses ContextH.dispatchEnvH. stepEnv and guardedEnv prove soundness through recursive calls and heap reentry. clientsEnv gives client replay. embedPlus_Env and closed_embeddingEnv preserve prior proofs. [FreshJ](hol/FreshJScript.sml) handles the v4 lexical slot and marker read through the existing slot and read rules.

## Strongest general result

[CoverageJ.full_driverJ](hol/CoverageJScript.sml) takes any well-formed program, actual successful online run and two functions lowering the source and residual bodies. The earlier ClosureG.unconditional_rowsG separately supplies a unique run. The following conclusions hold without assuming that the expression lowerers are correct.

- The emitted worklist has unique targets, resolved sites and the required entry.
- Removing predicates from the issued list yields the exact zipped rows, in order.
- Every key has a source lookup, a residual lookup at its assigned label, matching pruned formals and a witness argument vector. Every vector satisfying the key belongs to the graph.
- The entry has two source parameters and one residual parameter. The graph contains the entry for every dynamic argument.

The remaining implication is explicit in the theorem. If every generated predicate satisfies localJ, then the graph is closed and the entry has equal replay from the initial worlds for every dynamic argument and finite dialogue. This rules out proving closure by omitting inconvenient rows. It leaves open the proof that the actual lowering meets the predicates.

[TablesJ](hol/TablesJScript.sml) uses positions in the emitted list for labels. injectJ proves injectivity on emitted keys. The rank of a missing key has no semantic role. This is a formal numbering scheme. Correspondence with the names printed by Shen is a separate obligation.

## Local results available to the remaining induction

| File | Kernel-checked result |
| --- | --- |
| [ColumnsJ](hol/ColumnsJScript.sml) | recoverJ reconstructs full argument shapes after pruning. enterJ uses the embedded enter execution, including the empty-history case, to prove the selected key holds. |
| [DriverJ](hol/DriverJScript.sml) | synthJ and inductJ process all eleven deriveE cases. dispatchJ uses contextual shape reconstruction. This induction still requires satisfaction of the generated predicate. |
| [LocalJ](hol/LocalJScript.sml) | variable_resultJ derives a matching literal, variable or erased view from actual lookup. generated_callJ derives lookup and history premises for an emitted target given its argument certificates, shapes, ordered edge and legal history. |
| [CaptureJ](hol/CaptureJScript.sml) | scopeJ tracks only bindings used by each expression. Fresh and shared bodies inherit scope with the argument pushed on both sides. scoped_variableJ supports shadowing and erased views. fresh_bodyJ and shared_bodyJ still require the body induction hypothesis and the allocation conditions. |

## Exact outstanding work for #27

1. Bind the body functions in linkJ to executable lowerers for the entire classified syntax. Establish the source site, residual label, private marker freshness and allocation class for each emitted closure.
2. Prove by induction that lowering a derivation in scopeJ satisfies its generated predicate and produces a valid shape. The primitive case needs the concrete primitive decision, including folded projections and purity. The closure case needs the allocation conditions above. The call case needs the scan membership of each live edge and the ordered vector of lowered children. The separate local lemmas do not yet imply this simultaneous statement.
3. Instantiate that induction on each issued row, discharge EVERY (localJ k) checks in full_driverJ, bind the three manifest placeholders and check the exact conclusion in the audit. No test or theorem count can replace this step.

## Reproduce

Run `./verify-f9` for the archived audit, migration and evidence checks. Run `./package-f9-check` to rebuild the whole chain, or `./hol/package-f9-run` and `./hol/package-f9-audit` with v8 already built. The generator in [generate-j.py](hol/generate-j.py) shares the frozen antecedent rules and tactics across theories. Its check mode compares source text. HOL4 checks the resulting proofs.

[Audit](results/j/audit.log) · [Build](results/j/build.log) · [Fresh allocation rebuild](results/j/fresh.log) · [Capture build](results/j/capture.log) · [Live projections](results/j/live.log)
