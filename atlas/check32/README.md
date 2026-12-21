# AtlasCheck

This is an addendum to the v18 ledger. All earlier proofs, statements, certBound, the driver, and the three projections retain their previous bytes.

From the Atlas root, use the existing HOL4 and Shen JIT environment and run `./check32/run`. Set JIT_ROOT to the directory containing build/shen-jit. The script builds AtlasCheck, reloads v18 and the checker in fresh HOL processes, compares the four main statements by alpha equivalence, runs Shen and compares the results with ledger.json. Use `./check32/live` for Shen alone. The live harness converts only trusted test fixtures into Shen source. Never load arbitrary artifacts as code.

## Calling Shen

Follow the load order in live. Call (cc.boot) once in a clean process with a writable out directory. The checker uses the pinned online selector and collector. It never installs supplied rows, regenerates a replacement graph, or retries with another checker. Supply decoded data with an allocation-classified source P satisfying allocationWF, static datum S, raw rows R and derivations D.

* (cc.verify P S R D Ws) takes one [Key History] per row in order. History is the reverse list of ancestor keys before adding Key. At the path bound selection receives the empty path. Use legal keys throughout. The root witness has empty history.
* (cc.check P S R D) infers histories by walking supplied edges from the root and joining discovered histories back to row order. It fails closed when a row lacks a history.
* (cc.files P S [Root R] [atlas-v3 Root D]) checks the two entry headers and uses cc.check. The headers are outside specCheck.

Graph acceptance alone does not authorize executing a list by its last row. In particular, specCheck allows permuted rows. Use the designated entry when linking. This code expects encoded data suitable for the model. It is not a sandbox or resource limiter for hostile inputs.

## Proof boundary

For every allocationWF source and arbitrary S, R, D, HOL4 proves

    specCheck P S R D ⇔ ∃Ws. verify32 P S R D Ws
    specCheck P S R D ⇔ ∃Ws n. checkExec P S R D Ws n
    auto32 P S R D ⇒ specCheck P S R D
    specOnline P S R D ⇒ auto32 P S R D

graph.sml and reuse extend alignment to arbitrary graphs with legal row histories, a root and unique closed dispatch. tape.sml normalizes hidden histories beyond the path bound. verify.sml models cc.rows and cc.verify with the existing acalls semantics for select and collect. auto.sml simulates the worklist with lookups in the supplied rows. The separate clocked model uses enriched witnesses including edge lists. A successful finite clock suffices for soundness and a single threshold suffices for every row of a valid graph.

The witness quantifier matters. tests.shen adds a valid unreachable mk(3) specialization to split. An explicit history succeeds. Root traversal alone cannot find it. Automatic rejection therefore does not refute specCheck on arbitrary artifacts. No theorem asserts a total witness-free decision procedure for arbitrary graphs.

The Shen wrappers are hand implemented against the shallow equations. HOL4 does not translate or verify those wrappers, their native primitives, fixture reader or the JIT. The host tests exercise this boundary. See results/hol.txt for kernel conclusions and results/live.txt for the separate runtime evidence.
