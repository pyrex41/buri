# F14 · Public source and generated rows

## The decision

F13 proved that the raw domain admits an unfaithful shared closure. The old statement and its refutation remain in v13. Only [#27](manifest/v14/targets.json) has changed. Its input is the image of the executable HOL frontend on parsed Shen definitions. The target requires both aligned issued rows and closure of the concrete linked graph. No alignment or successful certificate check is an input. HOL checks that the parsed target has no free variables. It remains open. Targets 28 and 29 still quantify over the old raw domain, so a public theorem alone will not suffice to derive them.

## Results and limits

* [PublicO](hol/PublicOScript.sml) derives driver well-formedness after lexical allocation and helper emission. [ExecO](hol/ExecOScript.sml) proves validator equivalence and correspondence of the accumulator implementation to the declarative program after expansion. Every accepted input has a unique modeled run for every static datum. The old shared witness is excluded.
* [LinkO](hol/LinkOScript.sml) fixes the linker, specialization labels, parameter lookup, path-based site IDs and marker lowering. The proof of makerO computes both links for the effectful counter maker with a literal key. publicIssueO produces issued derivations and structural graph facts for every accepted run. publicCloseO still needs alignment.
* [RowsO](hol/RowsOScript.sml) derives both link equations by induction for variables, quotes, perform, conditionals and named calls including recursive edges and argument pruning. plainGraphO closes this fragment.
* [EscapeO](hol/EscapeOScript.sml) proves that all free variables of any lowerK result survive pruning. The marker is chosen outside that surviving environment. chainLowerO lifts this through arbitrarily many leading fresh lambdas whose source bodies use an outer variable. chainRunO closes all runs when every classified definition meets that syntax and capture condition. escapeRunO instantiates this on the live input `[[main [s x] [lambda a s]]]` for all static inputs, with no alignment premise.
* outstandingO proves an equivalence for every issued list. The remaining obligations are precisely the alignment checks on rows outside coveredO and chainRowO. The filter occurs only in the proof. The executable driver and certBound are unchanged. Cases outside the fragment include unrestricted primitive folds and views, indirect calls, sequencing, nested expressions containing closures and padded shared helpers. The source capture condition must also follow from classification.

## What crosses the executable boundary

The HOL input consists of triples with symbol names, symbol formals and datum bodies. The intended representation uses proper lists, numeric symbol IDs and unbounded naturals for fresh names. Site and slot numbers use disjoint progressions. The parser, interning, malformed raw rows and runtime resource limits are outside the model. Both sides of correspondenceO use normalizeO. No semantic preservation claim for expansion or lifting follows from this equation. The HOL functions are handwritten. No theorem yet interprets the Shen or KLambda definitions for arbitrary inputs. The linker uses HOL pattern completion and unspecified values outside the supported shapes. An unrestricted proof must establish valid shapes and correspondence to the emitted code.

## Replay

Run `./verify-f14` for recorded audits. Run `./package-f14-check` with the prior HOL toolchain for the full historical build. With F13 built, run `./hol/package-f14-run` and `./hol/package-f14-audit`. The audit checks exact bound target statements, support theorem names, hypotheses and tags. Additional statements in the ledger come from the pinned scripts. The new audit also checks that target 27 parses as a closed proposition.

Set JIT_ROOT to a Shen JIT checkout containing build/shen-jit. Run `./public-live` for 14 actual frontend comparisons including rejections. The transcript generator encodes both sides as HOL data. LiveO checks the equations by evaluation. Run `./counter-live` for identity and effects and `./contracts-live` for F1, F2 and F3 artifact comparisons. Live checks are regression evidence. Universal projection correctness is still open.

The v13 ledger generator now reconstructs the file inventory listed in its historical manifest. Previously it picked up later HOL scripts and reported drift. Every existing v13 pin and the digest of its manifest remain unchanged.
