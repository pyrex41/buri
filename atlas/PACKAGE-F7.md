# Manifest v7 · Certificate synthesis and target 27

The [manifest](manifest/v7/targets.json) migrates the closure predicate in target 27 from ContractGraph.closedB to RepairF.closedF. The previous statement and both counterexamples are recorded in migration. The validator compares every target and dependency with v6, allowing this one predicate replacement. The count remains 26 proved and six open.

## What now holds for every input

[ClosureG.unconditional_rowsG](hol/ClosureGScript.sml) starts with specWF alone. For every static datum, the embedded onlineV3 main program has a unique result. Its two output lists zip successfully. Each paired row has a matching source definition, realizable key of the right arity, exactly pruned parameters, a legal driving history and a deriveE proof with the emitted evidence. Keys are unique, the root exists, dispatch edges resolve, and the site properties hold.

[RowsG](hol/RowsGScript.sml) defines graphG for the actual emitted key set and supplied linked function tables and naming map. It quantifies over every argument vector satisfying the key. closure_iffG gives the remaining per-body obligations. rootG and graph_replayG connect a correctly linked root and closed graph to arbitrary finite client dialogues. Missing links must still be excluded when instantiating a full frontend. Root coverage matters because an empty graph would satisfy closedF vacuously.

## Why the migrated theorem stays open

[GapG](hol/GapGScript.sml) checks the following family against the embedded driver. The list in the second argument is literal program data. For each s, specialize that program at s.

```text
main(s,x) = pick(cons(s,perform(x)), hd(quote([s])))
pick(a,unused) = hd(a)
```

The driver correctly removes the second argument. The checkC premise of certF's mixed rule needs evidence for the entire source vector. The projection evidence requires a PairV result, while literal evidence produces ExactV and weakening produces AnyV. no_projectionG and no_checkG prove the conflict for all evidence. gapG inverts the other rules too. Without the shape restriction, the pruned rule would require the callee to return s even for Nil.

folded_refutationG includes well-formedness, exact online execution, both direct tableS links and injective key labels. Under those links no closedF graph admits the root certificate. [EntryG.direct_issuance_refutedG](hol/EntryGScript.sml) rules out universal direct issuance even with arbitrary graph choice. generated_gapG applies this failure to the graph synthesized from the actual result. These results concern direct linking with semantic root coverage. They leave room for a different verified lowering. They do not imply an optimizer miscompilation.

## The repair and its boundary

[SynthG](hol/SynthGScript.sml) computes successful-return claims from retained syntax. Literals have exact values. Pairs and argument spines have recursively inferred components. Other expressions carry AnyV and still require their evaluation proofs. No effect is run during inference. infer_soundG and dispatchG prove the rule for arbitrary expressions and arities. plan6 still requires purity of each omission, and each retained computation needs ordered semantic evidence.

[RetainedG](hol/RetainedGScript.sml) adds this rule to a separate extension named certPlus. It proves guarded soundness, client replay and embeddings for all certF certificates and closed graphs. same_graphG proves rejection by closedF and acceptance by closedPlus on the very same generated graph for every s in the example family. recoveredG proves replay for all dynamic inputs and finite dialogues. The extension does not change the audited meaning of certF.

The open universal step is a syntax induction turning every signedG derivation into a body certificate under the generated recursive graph. It needs a checker or lowering that handles the refuted case, plus a verified total link for every frontend form including closure allocation and indirect application. The example and the conditional dispatch theorem do not discharge that step.

## Running the checks

* `./verify-f7` rechecks archived results, including all 55 row bundles, and rejects modified arguments, targets and evidence.
* `./package-f7-check` rebuilds the prerequisite and new HOL theories. With Package F built, run `./hol/package-f7-run` then `./hol/package-f7-audit`.
* `./contracts-live` rebuilds the three projection stages and compares the earlier artifacts and the new .rows files. [v4/ir.shen](v4/ir.shen) emits them from the actual result. [contracts/rows.py](contracts/rows.py) independently recomputes their pairing and retained dispatch claims. [The live regression](contracts/folded.shen) checks effect order and outputs.

The [recorded run](results/g/) rebuilt the six new theories against cached prerequisites. The Shen writer and file parser are covered by executable comparisons. The HOL proofs operate on the embedded driver and term model. No fallback or retry route was added.
