# Atlas effectful call certificates

## A well-scoped counterexample

The online driver specializes this program with a static first parameter and a dynamic second parameter.

```
((main (s x) (call mixfx (perform x) s (perform (q second))))
 (mixfx (a b c) (cons a (cons b c))))
```

The key for mixfx is [hole, quote s, hole]. The driver moves s into the callee body. The residual call performs x and second in order. Removing that middle argument changes the arity from three to two.

Gap5.inter_gap proves that cert5 cannot justify this transformation under any graph hypothesis or environments. A successful perform changes the event list, so the all-pure rule cannot apply. The equal-arity rule cannot match. The leading-drop rule requires the first argument to be a leaf. The other rules fail by syntax or lookup. This is a limitation of cert5.

InterDriver.inter_online evaluates the embedded onlineV3 entry point for every static datum and every clock of at least 120. The clock is a sufficient bound for this example only. Wire6.mapped6 relates the classified input, emitted rows and injectively named machine tables through an inductive syntax relation. It combines exact execution, cert5 impossibility and cert6 closure. The syntax relation covers this example's fragment. Input data come from the archived core, IR and proof files. The importer and the correspondence from Shen source to the embedded equations remain outside this theorem.

## What changed

- Vector6 and Pruning6 relate two different argument vectors while tracking completion in both directions. A removed expression must have a pure5 proof of its quoted value. It can take extra fuel. A retained expression must be related at each smaller clock. Results, faults, effects and related heaps flow left to right.
- Call6.prune_call6 composes this with arity, lookup and specialized callee obligations. Checked6 adds the rule to a separate judgment. Complete induction on the observation clock handles recursive calls. Checked6.clients6 covers completed observations and finite future interactions with returned closures. Infinite traces inside a diverging call are outside the observation model.
- Auto6.derive6 constructs a plan and the retained proof obligations from pointwise column evidence. Auto6.selected6 connects the embedded enter decision to this rule for driving, generalization and folding. It still needs the column evidence and a corresponding callee row for all values satisfying the static positions. Dynamic positions are conservatively unrestricted.
- Work5.online_bundle proves execution of the embedded worklist, duplicate suppression, collection and final assembly. Link6.online_link6 derives a closed graph with unique keys, successful root and target lookups, and site registration. It assumes local selection and scanning on a closed set containing the root. At the frontier each edge must come from an empty-history enter call with a signature in the finite signature list. Link6.frontier6 derives canonical keys from those calls.
- Link6.site_graph6 proves that registered path IDs coincide exactly when paths coincide, including across rows. The registry traverses structural subterms and may include closure-shaped quoted data. It is a HOL construction. Correspondence with every original frontend path and the deployed allocator remains open.
- Inter6.inter_replay proves the example for all static and dynamic data in the machine semantics. The live tests observe event order with a zero-returning handler and verify argument placement with an echo handler. The HOL perform primitive records an event and returns zero. The echo handler is an additional runtime test.

## Remaining boundary

Universal cert5 issuance is false. The subsequent [shape proof](SHAPE.md) refutes universal cert6 issuance. The next proof must derive the local selection, scanning, frontier provenance and column hypotheses from arbitrary well-formed input, establish graph membership of all required callee environments and connect the generated closure sites to both ends of the lowering pipeline. The driver, optimization choices and serialized Atlas v4 evidence format are unchanged. There is no fallback or alternate specializer.

## Reproduction

Use the tool setup in WITNESS.md. Run commands from the Atlas root.

- `./verify-effects` independently replays the archived artifacts, including the new compiler and residual.
- `./effects-live` regenerates F3, F2 and F1, runs the distributed and closure examples and compares emitted files and deployment plans byte for byte. Set JIT_ROOT to a built shen-jit checkout.
- After the graph prerequisites, run `./hol/effects-run && ./hol/effects-audit && ./hol/effects-mutation`. The mutation reverses the retained effects and requires failure at inter_closed6.
- `./effects-check` includes the historical prerequisite builds. Logs and fixtures are under results/effects. The live replay counts 9,283 equations across 45 artifacts. This count measures independent replay coverage.
