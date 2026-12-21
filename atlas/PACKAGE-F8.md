# Package F8 · From online rows to semantic closure

Manifest v8 changes only the predicate in statement 27, from closedF to closedPlus. The embedding is RetainedG.closed_embeddingPlus. The audit keeps the first 26 statements proved. Statement 27 remains open because the proposed direct interpretation has a counterexample. No optimization or fallback path changed.

## What the kernel checked

1. [TreeH](hol/TreeHScript.sml) proves synthH by induction on deriveE for the embedded onlineV3 program. Each derivation gets a predicate on two environments and two machine expressions. This is a HOL construction over the emitted evidence. Shen does not serialize HOL predicates.
2. [InductH](hol/InductHScript.sml) proves inductH for all eleven constructors. A satisfied predicate gives certPlus for expressions and ordered argsH for vectors. A quoted result additionally requires a pure source computation. Local obligations include matching leaf values, lambda site and capture compatibility under every argument, primitive lowering and folded purity, and linked call targets. Generating a predicate alone gives no guarantee it is satisfiable.
3. [VectorH](hol/VectorHScript.sml) reconstructs a plan6 by induction on arbitrary argument spines. Omitted columns need purity. Retained columns have individual proofs. edge_columnsH extracts the column policy from orderedEdgeE. Recursive calls rely on graph membership and the retained shape implication entailsH. They never assume semantic closure.
4. [GraphH](hol/GraphHScript.sml) proves driverH for every well-formed input and actual specOnline run. It gives unique targets, sites, entry and an obligation list whose first projection is the exact zipped output, in order. closeH proves that discharging localH for every item implies closedPlus on graphG. localH checks the generated predicate for every matching environment. The linking tables and name map are parameters. Missing lookups can make graph membership empty, so this result alone cannot establish semantic entry coverage.

## Where unconditional closure fails

The [live example](contracts/forward.shen) instantiates the static datum with 40. HOL uses numerical identifiers with locally renamed parameters. For each datum s the source also embeds a quoted singleton containing s.

- main passes the pair (s . x) and x to relay.
- relay passes the pair (a . perform(x)) and the head of the quoted singleton to pick.
- pick returns the head of the head of its first argument.

The [residual](results/h/out/forward.ir) retains a shape view around a. [Emitted code](results/h/out/forward.kl) erases that view. pick returns 40, the unused pure argument disappears, and the two test calls still emit alpha then beta.

ForwardH.onlineH and ScopeH.wfH establish the symbolic execution and input scope. BlockH.linkedH checks both tables on this fragment. BlockH.rowH places the relay in the generated graph. inferG assigns AnyV to a variable. The retained rule therefore admits a pair with Nil as its head, although relay always receives a pair in that position. The double head cannot return s for this spurious input. The mixed rule also lacks evidence for the omitted projection. RejectH.gapH inverts every certPlus alternative. BlockH.blockedH proves failure of closedPlus for this graph, and GraphH.unmetH proves every issued obligation list has a failing item.

This is an incompleteness result for direct view-erasing linking with graphG. It leaves other lowerings open and gives no evidence of a wrong residual. The manifest placeholders for the universal source, target and graph functions still need verified definitions.

## A verified local repair

[ContextH](hol/ContextHScript.sml) isolates the exact difference. lost_guardH refutes entailsH at the pick key. env_soundH proves an environment-aware successful-return bound by induction on expressions. It consults the current binding for variables and recursively handles pairs. It never evaluates an effect to obtain a shape. dispatchEnvH proves the corresponding timed call rule for arbitrary arities. forwardedH proves the missing implication for the same key whenever the relay binding has the required shape.

This rule is separate from the frozen certPlus relation. Integrating it requires a sound extension or a verified lowering that makes the binding available to existing rules. Either route also needs a total linker, proof of source and destination lookup coverage, and proofs of all remaining local obligations, including closure captures and primitive folds. The live projection tests exercise instances of F1, F2 and F3. Their universal manifest statements remain open.

## Reproduction

- Run `./verify-f8` for archived evidence and the v7 to v8 migration check.
- Run `./package-f8-check` with the HOL4 toolchain for the full chain. With v7 already built, run `./hol/package-f8-run` and `./hol/package-f8-audit`.
- Set JIT_ROOT to the Shen JIT checkout and run `./contracts-live` to regenerate and compare the projections. See [live output](results/h/live.log), [incremental build](results/h/build.log) and [audit](results/h/audit.log).
