# Executable synthesis and argument reconstruction

[Version 2](manifest/v2/targets.json) binds targets 1–4 and 10–13. [The audit](results/ac/audit.log) checks the actual HOL4 conclusions of all 13 bound targets, plus supporting theorems. [Status](results/ac/status.json) leaves 14–32 open. The original 32 names, statements and dependency edges are unchanged. The version 1 file remains available for the historical Package B audit.

## The new synthesis theorem

```sml
derivesC ctx e k u ⇒
  ∃pf. srcSolve ctx e k = SOME pf ∧ checkC ctx e k pf ∧ (quietC pf ⇔ u)
```

SolveA.executable_synthesis quantifies over the contract grammar. This includes variables, quoted data, pair constructors, argument spines, events, projections and weakening at arbitrary depth. It gives the requested output shape and preserves the exact permission to omit evaluation.

Load contracts/language.shen and contracts/search.shen in that order. Try this example.

```shen
(let C [[x hole]]
     E [hd [cons [cons [q 3] [q 4]] [perform x]]]
     K [shape hole [q 4]]
     D (ct.synth C E K)
  [(ct.check C E K D) (ct.quiet D)])
```

The result is [true false]. The proof forgets one component of an inner pair before projecting the outer pair. Evaluation still has to perform x. ct.solve returns a singleton proof list or an empty list. ct.synth rejects failed requests. ct.edge and ct.close use this solver directly. The direct inference utility ct.prove remains available separately. No retry or substitute program is used.

The search generates direct candidates then their explicitly weakened variants. One weakening per node suffices since weakening always produces the same unknown result. The first candidate satisfying the requested contract wins. Search is finite and can require exponential space and time on wide expressions. The 384-argument test below exercises value reconstruction separately. It does not measure proof-search scalability.

## What HOL checked

| Target | Binding | Scope |
|---|---|---|
| 1 | ProverA.contract_synthesis_total | A finite executable search succeeds for every derivation. |
| 2 | ProverA.contract_synthesis_correct | The returned proof checks and its quiet flag matches the derivation. |
| 3 | ProofWireA.proof_encoding_faithful | An evidence term with a distinct name table and in-range variable references round-trips. decode_canonical rejects any wire that cannot be re-encoded exactly. |
| 4 | SubstitutionA.proof_context_sound | A simultaneous substitution mapping visible entries to suitably checked expressions preserves the contract. First-match lookup handles shadowed entries. The expression grammar contains no lambda binders. |
| 10 | ProverA.argument_shape_sound | In a satisfying context every successful machine evaluation of a typed argument satisfies the inferred shape. |
| 11 | Arguments.argument_reconstruction | For any finite key and matching values, restoring the retained values gives the exact original list and its environment for every equal-length formal list. |
| 12 | Arguments.generalization_preserves_contract | The embedded allocation-aware generalizer applied to a realizable historical key of equal arity preserves all matching inputs and introduces no new static positions. |
| 13 | Ordered.pruning_preserves_observations | Under closedB, static columns require pure5 evidence and retained pairs require certB. The generated pruning plan preserves related worlds, effect order, faults and the retained result vector in both directions, allowing different fuel. |

**Composition.** Arguments.selected_arguments uses the embedded driver's enter operation over arbitrary nonempty compatible histories and actual shape extraction. It proves weakening and restoration for the selected edge across drive, fold and generalize. The single-key specWiden denotes the unique result of the embedded generalize call using HOL choice. Existence and uniqueness are proved on its stated domain. RestoreRun.restore_execution combines checked shape evidence with ordered evaluation. Given a successful source run, the target stabilizes at the retained values in a related world and the original values restore exactly. The general pruning theorem also covers faults.

## Implementation boundary

hol/translate_search.py imports ct.search and ct.solve into typed HOL equations. hol/ops.shen freezes the supported helper clauses. hol/ShenOps.sml models their list operations and uses the HOL checker and result function for ct.check and ct.post. SolveA proves equality to the executable HOL search on every derivable input. The Python importer, interpretation of Shen patterns and library primitives, and mapping of raw names into interned terms remain outside that equivalence proof. This is a shallow source embedding. A proof of arbitrary Shen parsing, execution through KLambda, JIT resource availability or native correctness is still open.

WireReplayA.emitted_terms checks the actual argument and leaf evidence from both archived live runs against execution of the imported solver. hol/liveproofs.py maps raw S-expressions to data without constructing typed evidence. The codec theorem covers the interned evidence payload and name table. The file envelope and external text parser are separate. contracts/arguments.shen supplies standalone value-level restore tests. The arbitrary-arity proof targets HOL restore, prune and the embedded key selector. There is no general interpreter theorem about that standalone test helper.

The graph premises remain real. Package C requires proof of purity before omission and a related computation for each retained column. Package E must derive these facts from the actual driver for every source row. The live contract sidecar still recognizes a two-row unary call layout. Generalizing it to arbitrary rows and reconciling closure identities across representations remains work for D–G.

## Reproduction

Use the same HOL4, Shen/JIT and ANVIL prerequisites as CONTRACTS.md. Python 3.10 or newer is required.

- ./verify-ac checks archived artifacts and the frozen targets, then prepares the shallow source and wire imports.
- ./contracts-proofs runs Shen contract tests, mixed static and dynamic reconstruction up to 384 arguments, ANVIL and THORN.
- ./contracts-live runs all three projections and compares regenerated artifacts byte for byte.
- ./hol/ac-run rebuilds ten theories using existing prerequisites. ./hol/ac-audit checks conclusions and writes hol/build/status-ac.json. ./hol/ac-mutation requires rejection of a forged proof and a reversed history/key interface.
- ./ac-check also rebuilds the historical chain. The recorded results use existing historical HOL prerequisites and rebuild the ten new theories.
