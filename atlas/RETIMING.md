# Retiming, escaping procedures and certificate generation

## Result

The general exact-handle statement for all raw Core inputs and the current ordinal decoder is false. HOL4 proves this in [EscapeTests](hol/EscapeTestsScript.sml). The repair keeps source sites as proof metadata. [Origin](hol/OriginScript.sml) checks the reconstructed expression against the decoded syntax before assigning those sites. There is no source-program fallback.

The main positive results have two different scopes.

| Result | Inputs | Conclusions |
| --- | --- | --- |
| DirectCert.auto_generated | Source syntax in AutoEscape.fragment, static true | The actual embedded online main function produces the specified graph, all successful outputs coincide, the graph links and there is a structural proof for every dynamic argument |
| DirectCert.auto_clients | Same source judgment | Same completed adaptive client histories for every dynamic argument |
| FlexRows.retimed_induction and Dialog.retimed_clients | Any programs and heap shapes with a complete table and a finite flex derivation | Two-way convergence with related heaps, including recursive and indirect calls at different evaluation depths |
| Origin.restore_sound and restore_total | A predicted expression and ordinal decoding | Successful restoration produces exactly the predicted expression. Its own ordinal representation always restores |
| TimingReplay.pin_clients | The repaired pinning regression | Every dynamic argument and completed client history, with the actual Core and KLambda bytes independently checked |

The proof that every valid program satisfies the structural rules remains open. The live driver, the checked HOL4 fragment, and the previously replayed release are distinct scopes.

## Counterexample

The [input](hol/fixtures/renumber.core) is a direct, well-scoped Core argument to nova.sc. It chooses between two closed functions. The static guard is false. The generated [IR](hol/fixtures/renumber.ir) contains only the second function. It carries the binder and body, with no numeric site label. Preorder numbering assigns site 1 to the selected source function and site 0 to the only remaining [KLambda function](hol/fixtures/renumber.kl).

- driver_removes_site proves the result of the embedded online function, including its worklist run.
- both_links proves that both site assignments link to those same raw data.
- ordinal_mismatch proves the source returns Proc 2. The ordinal residual cannot return Proc 2 at any fuel.
- ordinal_refuted excludes every heap relation satisfying the exact-status retiming judgment for those two entries.
- stable_link_clients proves completed client equivalence with the original site. restore_survivor constructs this relabeling. stamp_text proves that relabeling leaves the rendered code unchanged.

This is an exact-ID counterexample in the model. The driver receives raw Core, bypassing the optional source normalization that lifts closed functions into shared factories. It does not demonstrate an observable Shen equality failure for two separately executed programs. A generally applicable release proof still needs origin tracking through multiple specialization keys or an explicit relation on handles that preserves aliasing.

## New derivations

[Retiming](hol/RetimingScript.sml) compares a completed result at depth n with a related, stable result at all sufficiently large depths on the other side. It checks both directions. The threshold is existential and local to the computation. The bind proof takes the maximum of thresholds for the argument and continuation. No global fuel multiplier is assumed. The fixed argument rule removes the former cold-body restriction.

[FlexRows](hol/FlexRowsScript.sml) uses structural induction inside depth induction. The former handles deleting a branch while the residual has the same depth budget. The latter guards recursive back edges, environment openings and overapplication. Lambda and thunk proofs recurse on the actual filtered captures. At indirect calls the target comes from the heap. The proof includes faults and exact procedure handles. [Dialog](hol/DialogScript.sml) permits any finite sequence of requests computed from all prior results and event logs. Clients can call previously returned procedures more than once. Timeouts are not observations of this interface. Neither wall-clock timing nor traces of a diverging execution are claimed.

[AutoEscape](hol/AutoEscapeScript.sml) derives the structural proof and the driving judgment by induction on the input syntax. [DirectCert](hol/DirectCertScript.sml) combines these with the real parameter, worklist, collection, link and execution rules. The source judgment permits a single main definition, dynamic variables, arbitrary nesting of unary lambdas, variable-operator application, perform and conditionals on the true static formal with arbitrary discarded arms. Lambda bindings cannot shadow the static formal. Each lambda must preserve whether its capture list is empty. There is no size bound, output graph hypothesis, supplied certificate or required proof of body equivalence. This theorem does not derive certificates for unrestricted recursive tables, arbitrary primitive folding, mixed pattern pruning or every inliner.

## Executable changes

[Syntax](base/syntax.shen) detects value-position closures before adding administrative binders. When closures can escape it also pins the free slots of outer operators. Nested operators retain an anchor. This matters even when the earlier procedure is immediately discarded. In the [previous example](hol/fixtures/before.core) a static capture vanished. The later procedure returned Proc 3 versus Proc 1. The [repaired example](hol/fixtures/retime.core) gives Proc 3 on both sides. The allocation and client proofs are in [TimingReplay](hol/TimingReplay.sml). This is a checked example of the normalization change, not a universal frontend theorem. The closure example build uses explicit serial seeds to keep generated names deterministic as the count of Shen helper definitions changes.

## Reproduce

Use HOL4 Trindemossen 2 and Shen/JIT 0.21. Set JIT_ROOT to the JIT checkout. Build caches and external toolchains are excluded. Run commands from the Atlas root.

- ./time-check regenerates the live cases, checks fixture bytes, runs the productivity prerequisites, builds the new theories and reloads 52 named results in a fresh HOL process.
- ./hol/retime-live runs just the Shen examples, including multiple captured variables and a comparison of direct specialization with the generated compiler.
- ./row-live compares 29 regenerated artifacts to the pinned release. ./online-test runs the large graph regressions. ./row-check rebuilds the separate full release proofs.
- [timing-audit.log](results/timing-audit.log), [timing-live.log](results/timing-live.log), [row-live.log](results/row-live.log) and [timing-release.log](results/timing-release.log) record the runs. The 5,056 historical release rows retain the scopes in [CLOSURES.md](CLOSURES.md). The new tests live in a separate fixture directory. Their additional generated compiler is checked by live comparison, outside the release index.
