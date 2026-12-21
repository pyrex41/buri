# Atlas totality and escaping closures

HOL4 proves that the embedded online driver finishes specializing every
well-formed core program at every static datum. The raw driver also has a
verified counterexample to universal optimization soundness. These two
results concern different properties of the same program.

## What terminates

* `EveryRow.wellformed` checks unique function names, a binary main, distinct
  formals, scoped variables, call arities and the recursive grammar in
  `Grammar.syntax`. Both branches must be legal. There is no termination,
  productivity, successful replay or graph-size premise.
* `DriveTotal.syntax_total` and `EveryRow.row_total` derive a planned row
  and scan at every legal key and compatible history. ActiveKeys and
  ActiveSearch instantiate embedding, widening and folding at onlineV2's
  paths. Numbers, FoldTotal, Projection and Primitives cover the driver's
  choices including residual operations and guarded arithmetic.
* `Totality.all_sources` determines the entire return value, including one
  structural derivation per row. Output keys are distinct, the root exists
  and every scanned edge resolves. With N input functions, once history
  length reaches N every outgoing key belongs to the canonical all-dynamic
  signatures. `CoreTotal.frontier_count` bounds this set by N. The prefix
  before that frontier can contain many more than N rows.
* `Totality.unconditional_productivity` gives a result z and fuel m such
  that for every n ≥ m, run of onlineV2 at its main path returns z.
  `CoreTotal.source_productive` lifts the result to every successful
  Front.sourceD elaboration, proving capture pinning preserves admissibility.
  The frontend starts with parsed forms. This proves neither a native
  resource bound nor that the specialized application terminates.

## What happens when a function escapes

`Relabel.graph_bij` constructs a WorldBijection from any injective
renaming of closed lambda sites. It fixes fresh odd handles. Equality
uses the alias theorem. `Equivariance.eval_re` transports all heap-machine
expressions at every fuel, including saved environments, effects, faults
and indirect entry. `Escaping.escaping_sound` composes that result with
retimed row certificates. It covers arbitrary finite, adaptive callback
sequences respecting handle renaming. A client can retain and compare
handles, but cannot depend on their numeric representation. General
optimizations require complete flex certificates and related initial worlds.
`Protected.generated_escape` derives issuance and replay directly for
the AutoEscape fragment with static true.

### Why universal raw soundness fails

Specialize `(main (s x) (lambda z (lambda x s)))` at true. Enter the
returned function twice in a single heap. The original inner lambda captures
s and allocates handles 3 and 5. The raw output replaces s with a literal,
so both entries reuse closed handle 2. This changes observable equality.
`CaptureBoundary` proves well-formedness, driver issuance, linking, both
executions and impossibility of a relating bijection. The raw files under
results/total are negative fixtures. This example concerns the modeled heap,
not a claim about Shen JIT's physical allocation strategy.

The Shen frontend already protects this capture. `ProtectedIssue` proves
the exact protected row and proof tree for every static datum, links the
row, and proves callback replay from both entry points. `Protected` checks
the two fresh handles. The independent v2 checker now rejects changes
in closedness for potentially observable lambdas. Immediate operators
and direct operator-only callbacks are exempt. This check alone cannot
establish all shared-site identities. Universal semantic correctness of
the protected pipeline still requires deriving the semantic relation for
every optimization and origin mapping. Runtime correspondence remains
separate. No failed check triggers another specialization or input copy.

## Reproduction

Use HOL4 Trindemossen 2 and Shen JIT 0.21 as described in WITNESS.md and
HOL4.md. Run from the Atlas directory.

| Command | Coverage |
| --- | --- |
| `./total-check` | Build prerequisites via witness-check, test the boundary, build and audit the new proofs |
| `./hol/total-run && ./hol/total-audit` | Rebuild the extension after witness-check and reload 166 named theorems |
| `./proof-live && ./witness-stress && ./escape-live` | Regenerate F3, F2 and all five F1 profiles, stress the graph and run both closure cases |
| `./verify-witness` | Replay the archived projection evidence without HOL or JIT |

The release used the existing prerequisite build, reran its witness audit,
built the extension and ran the live tests. See results/total for logs.
The theorem audit checks theory axioms, theorem hypotheses and proof tags.
The independent replay covers 7,950 equations including demos. The prior
HOL projection chains cover 7,641 equations. The projection tests compare
the archived outputs byte for byte.
