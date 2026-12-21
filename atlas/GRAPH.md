# Atlas graph proofs

## Why the requested theorem fails

The v4 driver and the v4 certificate relation disagree even on a single function. The counterexample uses this classified source.

```
((main (s x) (= s s)))
```

For every static datum s the driver chooses a single key with a static first argument and a dynamic second argument. It emits (q true) with derivation (= lookup lookup). Its machine expression is a literal. The source is a primitive equality over two variables. Inverting cert4 leaves no rule for a primitive against a literal. The result is semantically correct. The old certificate language cannot express that fact.

GraphBoundary.actual_fold evaluates the embedded online entry point, including its worklist and proof emission. GraphBoundary.impossible4 rules out a certificate for that pair for **any** programs, environments or graph hypothesis. Examples5.driver_graph_separation combines execution, well-formedness and failure of graph closure with success under the extension. The input and output in that theorem are explicit encodings. The machine terms are written separately. This is not a universal proof of the parser.

A second family passes a dynamic argument followed by a static one to a two-argument function. The driver drops the second argument. The v4 drop rule only removes a leading argument. Examples5.trailing_graph_separation proves separation for the graph of the two actual keys. Both families quantify over arbitrary static inputs and all clock slack above a sufficient execution budget.

## What changed

The original Shen driver, optimizer and cert4 remain unchanged. No fallback exists in this pipeline. Checked5 defines cert5 as a separate proof relation with a single guarded induction. It proves inclusion of cert4 derivations and closed graphs, plus soundness for finite adaptive client histories. The three additional rules cover computed constants, computed branch guards and calls whose argument lists can be evaluated without observable effects. Pure5 derives a finite threshold for the latter computations and allows different fuel on either side. The existing rules still handle effectful code in their respective cases.

Selection5.choose5 proves that the embedded enter routine selects a matching key and reconstructs runtime arguments for every valid ancestor history and shape input, including the empty frontier. Dispatch5.actual_dispatch derives the corresponding call certificate given pure argument derivations on both sides and the selected target table lookup. It does not assume a certificate for the selected callee. The recursive row obligation remains in rows5 until graph closure.

Sites5.site_unique proves injectivity of the first-index mapping for registered paths. Sites5.origin_step combines the driver's abstraction header and proof emission with wrapping under a common registered site. Its hypotheses include the child certificate, scope and live-variable facts. The predicate does not prove that the emitted payload decodes to the chosen machine child or that Shen always supplies the right policy.

## Executed evidence

The artifact named onlineV3 in HOL is also the v4 online driver. The run script compares those core files byte for byte. Issue5 executes the driver from main and proves the exact encoded keys, IR rows and proof trees for ten cases, with arbitrary extra fuel. These include duplicated fresh origins, shared helper sites, marker collisions, recursion, folding and whistle generalization. The fixture importer emits data and HOL checks the driver result. The earlier v4 examples and the three extra cases use the same self-applicable specializer.

Grow5.growing_graph proves closure of the imported growing-key graph. A static counter starts at 1, becomes 2 by arithmetic folding and moves into a generalized recursive row. Two residual closures refer to the same fresh source origin. Grow5.growing_replay gives equivalence for every dynamic datum and finite adaptive dialogue. The negative test changes just the folded 2 to 3 and requires the proof of growing_graph to fail. The importers model KL names and site numbering outside the kernel.

## Remaining theorem

Universal cert4 issuance is refuted. The subsequent [effects proof](EFFECTS.md) refutes universal cert5 issuance. Universal issuance for its successor requires deriving the local premises from every actual driver step, including effects interleaved with arbitrary argument pruning, proving reachability and lookup for all residual keys and proving frontend and backend site correspondence. The ten exact executions are not a substitute for this induction. The HOL observation model covers completed calls and finite histories, excluding infinite effect streams within a diverging call.

## Reproduction

Use the tool setup in WITNESS.md and run from the Atlas root.

- `./verify-graph` replays the archived v4 suite and three extra compiler/residual pairs using Python.
- `./graph-live` reruns self-application, the distributed profiles, the closure tests and independent replay. It compares regenerated artifacts and deployment plans byte for byte.
- With v4 prerequisites built, run `./hol/graph-run && ./hol/graph-audit && ./hol/graph-mutation`.
- `./graph-check` includes the historical prerequisite builds.

The logs are under results/graph. Refer to the earlier v4 documentation for the proof for gen4 and the mutually recursive example.
