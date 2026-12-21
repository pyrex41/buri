# Shared closures and checked optimization

The original regression is fixed on Shen/JIT 0.21. Two specialization keys still produce two functions. Both call one shared closure factory. HOL4 checks the generated compiler, generated residual and comparison to the original program. A separate general theorem covers all artifacts admitted by the HOL release rules.

The last replay reloaded 70 theorem checks across a dependency audit of 30 theories. See [sharing-proof.log](results/sharing-proof.log) and [sharing-live.log](results/sharing-live.log).

## Reproduce

Run from the Atlas root with hol and Holmake on PATH. Set JIT_ROOT to a built Shen/JIT checkout or use the default .tools/shen-jit.

```sh
./verify
./universal-check
```

The first command tests the structural validator, including a historical bad output, a positive control for identical syntax at different locations, and both repaired stages. The second command regenerates the regression under the real generator and compiler. It checks artifacts in HOL4, reloads the theories in a separate process, and checks hypotheses, dependency tags and local axioms. When Bridge is absent the command runs ./clock-check first. Rebuild with ./clock-check after changing the imported source or bridge. Use ./stage-check for the complete, separate Atlas byte and execution replay.

| Question | Evidence | Boundary |
| --- | --- | --- |
| Can two specialized callers share one closed lambda? | Identity.key_independent, Boundary.repair_worlds, live reload | Generic lemma for a qualifying helper. End-to-end proof for the regression. |
| Can two separate sites with identical text stay distinct? | Live twins program, checker positive control | Tested, including a collision with nova.site0. |
| Does an escaping capture remain fresh after pruning? | Identity.anchor_fresh and anchor_eval, live branch test | Lemmas cover the inserted read. Selection of every insertion site remains outside the general proof. |
| Is an optimizing implementation available for every program? | Publish.specialize_sound and closure_clients | Executable HOL machine artifact. Preserves every depth and world, including subsequent closure calls. |
| Is every released result correct? | Gate.total_optimizing_release, Choice.checked_pipeline | Universal over the HOL admission relation and completed observations. |
| Does the embedded worklist terminate? | See [ONLINE.md](ONLINE.md) for Agenda and Raw. | General drive productivity and semantic row proofs remain open. |

## The identity bug

The original program compares two calls of mark, which returns a closed identity function. The calls supply different static arguments. The old residual duplicated the lambda. In [proof/shared/shared.cert](proof/shared/shared.cert), both mark rows have the same single edge to a helper with an empty parameter key. The helper appears once. The previous split is still exercised through n.core-source as a negative control.

[base/syntax.shen](base/syntax.shen) now performs sharing after expansion, validation and pinning. The pass walks syntax in source order, leaves quoted data opaque, and threads a fresh-name counter and helper list. It avoids names in the source. A direct lambda operator of apply cannot itself escape. The pass descends into its body. It preserves the boundary of a closed lambda by putting it in a nullary definition. A pinned escaping lambda with a conditional body gets a read of its pinned variable so pruning a branch cannot erase the last reference.

There are two opportunities to duplicate a site. Even after Atlas had emitted exactly one helper, the live JIT returned false. The v0.21 lowerer copies lambdas while inlining small definitions. See the equality rule in docs/semantics.md and small? in src/lowerer/inline.shen in the JIT checkout. The current workaround adds 16 sequences with a discarded zero to the helper. These contribute 48 syntax nodes before counting the lambda itself, above both untyped inlining thresholds. They consume model depth. The helper lemmas account for that cost. The additional syntax increases specialization work. This is a version-specific workaround. Change it when a supported no-inline control or a site-preserving lowerer is available. The live tests check the behavior again after loading the generated file into a clean process.

The release emitter uses explicit counter offsets for the three reproducible Atlas stages. Those offsets were already part of the certified naming policy. This keeps fresh symbol allocations during Shen loading from renaming an entire deployment. Ad hoc generation continues to use gensym.

## What HOL4 establishes

[BoundaryScript.sml](hol/BoundaryScript.sml) relates the exact repaired input datum to the loaded functions. The proof executes the original Atlas generator at entry 1688, checks all 160 compiler equations and executes entry 159 to produce the four-definition F1 program. The result uses entry 3. At depth 32 the original, normalized source and generated residual agree on the entire result and world for every dynamic argument and starting world. Depth monotonicity lifts this to completed observations at any depth. The old residual has a kernel proof of rejection. The new one has a kernel proof of admission.

The general proof splits into two routes.

1. [OptimizeScript.sml](hol/OptimizeScript.sml), [DriveScript.sml](hol/DriveScript.sml) and [PublishScript.sml](hol/PublishScript.sml) implement static substitution, dead branch removal, pair construction, equality and checked arithmetic folding. A failed primitive remains dynamic. View accounts for the source depth of eliminated operations. The whole-table transformation preserves recursive dispatch and leaves lambda bodies and captures intact. Unknown calls reuse the original graph. The optimized loader theorem covers all three self-applications of the reference binder. Its result lives in HOL's executable artifact type.
2. [GateScript.sml](hol/GateScript.sml) admits a linked search result through a checked graph plus machine bridges, or through a proof of matching entire worlds at sufficient depths for all inputs. [Release.sml](hol/Release.sml) uses the graph rule for the production generator, compiler and 21 members. [Select.sml](hol/Select.sml) checks the exact source, input, target and entries against a closed theorem. A wrong or absent certificate selects the verified optimizer. [Choice.sml](hol/Choice.sml) exercises both paths, checks a pruned effectful branch and the result 7 + 8, and checks that overflow remains dynamic.

The existence proof does not require a termination hypothesis about the candidate search. The selector accepts an optional proposal. It cannot preempt a running Shen process. Linked certification proves completed observations, while the local optimizer additionally gives depth-by-depth world equality. The selector is a HOL tool. Calling nova.gen directly or running the ordinary Shen deployment scripts does not invoke it automatically. The structural Python validator is a separate early check.

The embedded worklist now widens calls using the length of the source and the current path. See [ONLINE.md](ONLINE.md) for the checked results and the remaining obligations on drive, the sharing traversal, and row correctness.

## Búri handoff

I checked the [v0.21 plan at a6e7fa78](https://github.com/pyrex41/buri/blob/a6e7fa782e41fea384046ccdb55ce948fa251121/docs/shen-jit/plan.md) and the [preceding dispatch work](https://github.com/pyrex41/buri/commit/6537bcf9c1d9c2ed2191c9c6fbb9ea1d3d835cce). The plan records 64 historical JIT modules with 118 of 1,664 obligations typed. JitLowerRel is the next dependency for eleven modules. The v0.21 lane has seven ground dispatch comparisons with host and QEMU probes. The production artifact and historical semantics have different version boundaries.

The most useful next interface is a theorem about closed closure allocation during inlining, including whether two callers can observe different identities. The source witness, emitted KLambda, counterexample and corrected result are under proof/split and proof/shared. The Atlas run exercised a local native 0.21 JIT with kernel 43.9. It did not establish equivalence to Búri's locked RV64 ELF.
