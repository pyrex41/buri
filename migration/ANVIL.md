# ANVIL fit for Búri

Source inspection of pyrex41/ANVIL at a17782c. No Búri proof runs yet.
The statement review gate in docs/HOL4-MIGRATION.md still applies.

## What to reuse

* tools/anvil-planner.shen records facts with IDs, dependencies, base
  premises and a rule label. anvil.auto-plan-kb computes reachability
  from the goal, builds premise slices, then passes steps to
  plan.execute-tarver-plan. Capture the data before execution. The trace
  may omit rewrite positions, substitutions and equality explanations.
  Where a step is underspecified, ask HOL4 to reconstruct it from the
  named premises under a bound. Leave the goal open on failure.
* tools/anvil-plan.shen exposes plan.induct-nat. It constructs a schema
  for the THORN knowledge base. HOL4 must instead instantiate its own
  induction theorem, produce the base and step subgoals, and verify
  the scope of every hypothesis. Never import an induction axiom.
* tools/anvil-verify.shen contains structural list induction and
  equational search. The planner is useful for proposing intermediate
  terms. HOL4 owns datatype exhaustiveness, freshness and congruence.

## First comparisons after review

| Source ID | Candidate experiment | Required check |
|---|---|---|
| Arithmetic.nadd_standard | Peano induction | Reconstruct both cases using HOL natural induction |
| Arithmetic.compiler_continuation | Rewrites in each expression constructor | Generalize both continuation and stack before induction |
| Equality.check_sound_under_rules | Case splitting on checker results | Preserve the rule-validity hypothesis and arbitrary interpretation |
| Wire.read_complete | Search for arithmetic and list lemmas | Check height and fuel inequalities explicitly |
| Lambda.Lexical.fuel_step | Split returned, raised and exhausted results | Preserve evaluation order and closure environment |

The last four require custom datatype or nested case handling. Their
coverage is unknown. Compare against plain HOL4 under equal CPU and memory
budgets, recording per-goal digest, replay status, wall time and evidence
size. Include a false continuation rewrite, malformed certificate, dropped
case and wrong dependency as negative controls. Require fresh replay with
ANVIL unavailable. Do not use proposed rewrites to change source semantics.

## Synthetic reconstruction check

Run `scripts/check-replay` with a sibling ANVIL build or set
`ANVIL_PROVER` to its trusted prover executable. The Shen fixture calls
the case planner and slices its reachable steps. The runner checks that the
single emitted record matches the saved fixture. Use
`scripts/check-replay --offline` for fresh HOL4 replay without ANVIL.

The supported slice contains one implication and one fact over two fixed
atoms. HOL4 parses bounded data, applies MP, discharges the two specified
hypotheses, and checks the exact conclusion and empty assumption list.
The banner is inert. Five mutations exercise result, premise, record count,
syntax and size. This checks the transport and a single inference only.
General proof graphs, induction, case reconstruction and Búri goals remain
pending statement review. The fixture supplies the implication explicitly.
