# The uncapped online supercompiler

The old worklist aborted when the count reached 12,000. There is no configuration counter in the [Shen program](base/online.shen) now. Search still uses a whistle, generalization, folding and self-application. The new path rule can trade away specialization on long call paths.

## How the search stops

Let D be the number of source definitions, including any helpers. An item stores a key and the path of its ancestors. While the path has fewer than D entries, the usual matching and embedding rules apply. Otherwise work passes the empty history to drive. In that mode enter folds every named call to a key containing its callee and one hole per argument. It retains all actuals. The separate history used by collect still grows, so crossing this boundary cannot restart specialization. The first body found for a key wins.

The tree down to that frontier is finite when each driven body has a finite set of calls. Beyond it, well-formed signatures give a finite pool of canonical keys. A fresh key decreases the number of unused keys in the combined pool. Skipping an already expanded key shortens the pending list. This lexicographic argument works with arbitrary branching, revisits and cycles. It gives no practical time or memory bound. The current seen scan can still require quadratic work.

## What the kernel checked

| Result | Scope |
|---|---|
| [Agenda](hol/AgendaScript.sml) termination and visit_closed | Abstract worklist for any successor function with a finite frontier. The result includes the root, has distinct keys and covers every successor of every expanded row. |
| [Raw](hol/Raw.sml) visit_run, frontier and online_termination | The real embedded Atlas main, work, push, seen, room, holes, fold and actuals. Given productive local steps and finite frontier keys, evaluation stabilizes at a closed graph. The canonical fold retains the exact argument sequence. |
| [Driving](hol/Driving.sml) driver | Discharges select, parameter and collector execution from syntax-directed derivations. Includes lexical lookup, static and dynamic branches, closures, perform, call argument traversal and nested edge discovery. Some leaves still require execution proofs. |
| [Online](hol/OnlineScript.sml) graph_accepts and correct_stage | Per-key base and recursive preservation laws plus a root observation law yield equivalence for the linked program given the two machine correspondences. The step for each key needs only its callees. F3 and F2 instantiate the projection relation for the shipped generator and system compiler. |
| [Loop](hol/Loop.sml) and [Recursive](hol/RecursiveScript.sml) actual_recursive_specialization | Unconditional specialization, linking, ordered labels and observational equivalence for the recursive source below, over every static datum, dynamic argument, initial world and completed observation. |
| [Atlas pipeline](PIPELINE.md) | Exact stage execution, generated files and semantic preservation for 21 deployed member configurations. |

The recursive regression is the single definition below.

```shen
[main [s x] [if x s [call main s x]]]
```

The static datum stays symbolic during generation. Matching the ancestor removes the static parameter, creates a self-edge and closes the queue. True returns the static datum. False times out at every fuel depth on both sides. A non-boolean guard faults. For nested static data, reconstructing a literal can change the required evaluation depth. The result compares completed observations, with the divergence case proved separately.

## What is still open

There is no theorem here that every program accepted by the sharing frontend supplies the premises of Raw.driver and Online.correct_stage. [PRODUCTIVITY.md](PRODUCTIVITY.md) proves ordinary enter for eligible keys, including matching, embedding and generalization. Primitive success and eligibility still require evidence. Embedding has no representability premise. One must show that every reachable row is well scoped, has the expected arity and supplies the required scan and frontier invariant. The new symbolic row rules derive the machine correspondence for a first-order fragment including effects. Deriving certificates for arbitrary generated bodies and closure sharing remains open. The older frontend without sharing has a checked counterexample in Boundary. Native execution and resource exhaustion are outside these results.

The online proofs use no fallback rule. The separate conservative release policy remains available in the older universal suite. It supplies none of the online conclusions.

## Reproduce

Run from the Atlas directory. Use HOL4 Trindemossen 2 with hol and Holmake on PATH. For live tests set JIT_ROOT to a built Shen/JIT 0.21 checkout or install the local tools.

```sh
./verify
./online-test
./stage-check
./online-check
./universal-check
```

Run sequentially. The stage replay builds the clock and bridge theories. On a clean tree online-check builds these if missing. After changing a source or a certificate rebuild with clock-check before reusing the cache. The live stress test asks the actual driver for a root and 16,384 distinct leaf keys. It then compares direct and generated stages on a countdown and the recursive regression. Only the terminating branch of the regression runs in the JIT.

Current evidence is in [online-audit.log](results/online-audit.log), [online-test.log](results/online-test.log), [stage-audit.log](results/stage-audit.log), [clock-audit.log](results/clock-audit.log), and [capture-online.log](results/capture-online.log). Earlier benchmarks, service tests and unrelated toolchain logs in results are historical. No new throughput claim is made.
