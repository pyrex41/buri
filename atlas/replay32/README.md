# AtlasKLReplay

Run `./replay32/run` from the Atlas root with the same HOLDIR, HOL4 tools and JIT_ROOT as buri32. This runs the prior ledger and live suites, regenerates both source captures, builds the new theory and audits its exports in a fresh process. Use `./replay32/compare /path/to/buri` to compare all seven vendored HOL dependencies with a checkout. The original Búri pin and certBound stay frozen.

## What runs in Búri

The host supplies the source, static input and candidate history tape. It checks the tape round trip, key uniqueness, root, signatures and history validity, then constructs KLambda code for that tape. The residual and proof are runtime inputs. Every legal row invokes the compiled selector. Búri collects edges from the selected body, checks coverage and compares the generated rows and proofs with the inputs. Selection can run three times per row. This proof prioritizes the execution boundary over throughput.

The kernel computes `parseR driverBytesR = SOME specSelf` using the actual 9,729-byte dump of alloc.online, a fixed symbol vocabulary and the integer literals present in this dump. This decoder targets the canonical dump format. Its theorem concerns this exact input. The capture script compares a fresh dump with the allocation fixture. The reload audit compares the bytes with the HOL definition.

* fragment_simulation covers successful evaluations of expressions in safeR under a supported function table and packed arguments. The predicate excludes unsupported syntax. The theorem makes no claim about arbitrary fault or overflow behavior. driver_supported checks the 56 definitions used here.
* selector_execution and collector_execution use real ECall instructions for driver entries 22 and 28. Their domain and scan premises follow in rows_execution from legal histories and the existing productivity results. There is no host selection or second Atlas execution clock.
* fuel_threshold gives the exact empty-trace Boolean verdict for every raw witness and every machine fuel on allocationWF sources with unlimited stack. Below the threshold execution exhausts. A malformed tape yields false once execution finishes.
* replay_specCheck exposes Búri run directly. source_specCheck constructs the store from the decoded driver. replay_closedBound derives the frozen graph condition. online_replay supplies a walk witness for modeled outputs. General specCheck permits disconnected rows, so arbitrary graphs still quantify over explicit witnesses.

## Handwritten checker boundary

The native script loads check32/check.shen with the Atlas prelude and captures the ten definitions returned by Shen ps. Its byte comparison intentionally detects changes to generated names. The kernel reads this restricted symbol, Boolean and list format and passes the forms to Búri's own parse. native_signatures and native_install cover all ten definitions, including the exact EDefun installation transition. native_edges_body identifies the actual compiled cc.edges expression. curried_call and native_edges_execution prove how the three applications execute assuming fn produces the correct partial application, the collector is linked and its body returns the specified result.

The replay equivalence concerns generated KLambda and the imported sc_verify equations. The captured checker uses curried calls via fn, a different calling convention from the packed driver. Full correspondence needs a verified adapter for fn and the selector and collector, the remaining library calls and error paths, then a proof for the captured cc.verify body. The compiler from handwritten Shen to the ps output and native machine execution remain outside this theorem. The live suites provide regression evidence only.

See ledger.json for statements, dependencies and remaining obligations. The kernel transcript is in results/hol.txt.
