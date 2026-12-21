# Which theorem can Atlas actually prove?

## Result

The exact universal cert6 statement is false. ShapeWire.refute6 proves the failure for the embedded online driver and every static datum s and dynamic input x in this program.

```
((main (s x) (call pickfx (cons s (perform x))))
 (pickfx (a) (hd a)))
```

The residual call keeps the effect and passes a pair. Its callee returns s directly. ShapeReplay.executionS proves identical evaluated results and worlds at every clock, for every s, x and starting world. This theorem concerns evaluation of the entry bodies in the HOL machine model.

The old judgment cannot prove this correct transformation. The perform prevents the all-pure rule. Both the equal-arity rule and the pruned rule must admit a call with a single Nil argument. The latter only checks static positions with fits6. Every pattern that keeps that argument admits Nil. The original hd then faults and the residual returns s. ShapeGap.no_graph proves impossibility for **every** graph N under the two relevant lookups. ShapeWire connects this result to the classified source, emitted tables, injective key naming and the exact onlineV3 run with any clock at least 120. That clock is only a sufficient witness for this family.

## Unbounded positive result

BridgeShape.issuanceS begins with wfS and the lookup of main in the input program. For every static datum it obtains a unique result for the embedded entry point, including rows and derivation trees. It proves edge resolution, site registration and injectivity, a closed cert6 graph over the decoded output, and entry membership for every dynamic input. BridgeShape.observersS connects closed graph membership to finite replay. No rule changes or fallback path were introduced.

The exact grammar in LocalShape.syntaxS has four constructors. Bodies can be arbitrarily deep and the finite source table can be arbitrarily large.

| Constructor | Meaning | Proven behavior |
|---|---|---|
| DoneS | quoted literal | drives and scans as a leaf |
| SendS | perform on a child | preserves child and event |
| BindS | annotated unary closure | emits the source path and retains the body |
| JumpS | zero-argument helper call | resolves through the online worklist, including recursive cycles |

The entry has two parameters. The first is dropped. Helpers are nullary. Names must be unique, main must exist and every jump must target a defined helper. The grammar has no variable reads or branches, so bodies have no free captures and each row generates at most one outgoing call. Policies are carried as symbol IDs. Site numbering is defined by the HOL registry and applied to both sides. This proof concerns classified driver input and a normalized machine interpretation. It does not cover host parsing, native allocation, or the full Shen runtime.

| Obligation | Discharged by |
|---|---|
| Actual embedded drive and select equations | LocalShape and RowsShape |
| Generation, scan and origin containment by structural induction | RowsShape.drivesS |
| Actual row body and proof-tree syntax | RowsShape.surfaceS |
| Local generation and frontier from source well-formedness | GraphShape.totalS, witnessesS, closedS and frontierS |
| Worklist closure and path registration | CompleteShape.actual_graphS |
| Closure of the semantic graph under recursive calls | IssueShape.close_graphS |
| Decode the unique syntax of each reachable emitted body | BridgeShape.uniqueS, roundS and decode_exactS |

The decoder uses the source table to order reachable names. It reads bodies from the emitted row and evidence functions using the worklist lookup. Decode correctness requires a matching row for every such key. The closure of the output and the site's source path come from the induction, with no user-supplied proof graph. The machine interpretation erases the drive/fold reason.

## Shen proving local contracts

I used [ANVIL at a17782c](https://github.com/pyrex41/ANVIL/tree/a17782c0d2dacae95c125210954a0fb2cc1e7915) with Shen/JIT 0.21 and ShenOSKernel 43.9. The archive contains the Atlas inputs and evidence. The ANVIL toolchain is external.

1. shape/anvil/contract.shen defines value and shape witnesses and verifies reconstruction by structural induction and a known-head law. The laws range over that algebra. The total scalar accessors in the test algebra are only used on pairs by the reconstruction theorem. They do not model Shen faults.
2. shape/anvil/intro.shen uses THORN through ANVIL to prove that a pair with known first component and arbitrary second component satisfies its key. The resulting prf.txt is archived as results/shape/intro.txt.
3. hol/trace.py extracts three constructor steps. ShapeReplay consumes the entire prefix tree and applies the existing HOL holds_pair, holds_literal and holds_any theorems to a fixed universally quantified goal. Reversing the children fails at thorn_intro. THORN's clauses are never installed as HOL axioms. The parser is deliberately narrow. Unsupported traces fail.
4. ShapeReplay independently proves the reconstruction and head properties for the HOL holds relation. The replayed introduction lemma supplies the shape needed to certify this callee. The ANVIL induction manifest is a build record. The ANVIL induction proof itself is not imported. The whole-example execution proof is independent of the THORN transcript.

## How to measure progress

Track proof coverage by source constructor and binding environment. Count a case only when generation, typed interpretation, semantic preservation and graph closure compose from source well-formedness alone. The four cases above meet that standard within their grammar. The full language has no defensible percentage complete.

The next contract should state that every successful argument evaluation satisfies the selected shape, including pairs with effectful children. Require the callee only on environments satisfying that shape. Preserve this fact through generalization, folding and argument pruning. Replacing fits6 by holds without proving the caller premise would be unsound. Then add variable reads under captures, multi-argument calls, branch fan-out and the remaining primitive cases to the same induction. Keep the negative theorem for the frozen cert6 relation.

## Reproduce

Start at the Atlas root with the tools from WITNESS.md. The independent replay uses Python. For live execution set JIT_ROOT to the built Shen/JIT checkout. For Shen-side proofs set ANVIL to the absolute path to the ANVIL executable.

- `./verify-shape` checks the archived artifacts.
- `./shape-live` runs the three projections, the distributed profiles, the effect and closure examples and byte comparisons. The replay covers 9,408 equations in 47 artifacts.
- `./shape-proofs` runs ANVIL, rechecks its manifest, requires failure for a wrong projection and compares the newly extracted THORN steps with the archived steps.
- After the effects prerequisites, run `./hol/shape-run && ./hol/shape-audit && ./hol/shape-mutation`.
- `./shape-check` includes the historical builds. The recorded results are from rebuilding the new theories on existing prerequisites.
