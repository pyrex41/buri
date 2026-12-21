# Recursive contract graphs

**The five Package B targets are proved for the HOL heap machine.** The crucial theorem is universal in the source table, residual table, graph, observation depth and row.

```sml
Theorem contract_fundamental:
 closedB p q N ⇒ ∀n l a r b. N l a r b ⇒ timed (certB p q N) p q n l a r b
```

A row relates two expressions in two environments. N is a predicate on rows. It can describe infinitely many environments using a finite set of program clauses. The theorem needs no acyclicity, graph size or successful execution assumption. It does require closedB. Closing this premise for every output of the actual online program remains target 27.

## Why a cycle is sound

1. A row has a finite local derivation in certB. The checked call rule validates the source argument expression and contract, requires a related residual argument computation, and resolves both function names at equal arity. For every successful argument value of the right length satisfying the contract, the corresponding pair of instantiated callee bodies must belong to N.
2. There is no general rule allowing a row to cite itself. Named call boundaries guard graph references. Lambda bodies require structural evidence. The caller's proof supplies the shape before the callee can use it.
3. contract_guarded_step combines induction over the local derivation with results at smaller observation depths. guardedB proves this together with re-entry through closures by complete induction. The depth-zero case is idle. The argument does not impose a recursion cap on the generated program.
4. contract_fundamental specializes this induction to graph members. timed compares evaluations from related worlds. A non-timeout outcome on either side must be matched by a stable related outcome on the other, allowing different fuel. graph_observers gives equal finite replay observations, including further applications of returned closures. This result does not address productive infinite event streams.

## Frozen targets

| ID | HOL4 theorem | Meaning |
|---|---|---|
| 5 | ContractWorld.contract_world_monotone | Related worlds stay related when old bindings are preserved and new slots have related openings. extended_clients carries replay equivalence to these worlds. |
| 6 | ContractGraph.contract_guarded_step | All 27 constructors preserve the step-indexed relation under the induction hypotheses. |
| 7 | ContractGraph.recursive_call_sound | A checked edge uses the closed graph at depth n to establish the caller at depth n+1. The noncircular proof inside target 6 uses callC directly. |
| 8 | ContractGraph.contract_fundamental | Every closed graph member satisfies timed at every depth. |
| 9 | ContractGraph.legacy_certificate_embedding | Each cert6 derivation embeds structurally into certB. legacy_closed transfers graph closure. |

The world relation pairs the same numeric heap slots. The equal-arity checked call passes the same value to both sides. Different argument representations, arbitrary closure renaming, shared sites across keys and general argument removal still need Packages C and D. The legacy embedding is a proof of inclusion. There is no second execution path.

## The cycle test

ContractCycle.tableB defines two rows. Each takes a packet with known head s and unknown tail. On a true tail the source returns the head. On false it emits the head and calls the other row with the head and a new tail. Row 0 sends false and row 1 sends d. The residual uses a literal s in place of every head projection. Both edges must establish the packet contract. The proof of cycle_closed is uniform in s and d.

With false input and d true the run visits 0, 1, 0. cycle_result computes the original result at a sufficient witness clock of 24. two_effects uses mutual_clients to prove the residual replay has events [s,s] and result OK s. The general proof has no fixed clock. The example tables are constructed in HOL. They demonstrate graph expressiveness independently of the online driver's ability to generate such proofs.

## Manifest and audit

[manifest/targets.json](manifest/targets.json) is version 1. IDs follow the original checklist. Dependencies record logical prerequisites, so target 7 uses 8, which uses 6. The JSON file is frozen with targets.sha256. Change goals by introducing a reviewed new version. This checksum detects edits and provides no authentication. The status report is separate in results/package-b/status.json.

All 32 statements are HOL-parsed Boolean terms. Free variables in theorem statements have the usual implicit universal interpretation. The 27 unbound schemas use abstract spec-prefixed interfaces. Those interfaces stand for implementation operations to be defined and bound in later packages. Parsing a schema earns no proof credit. For a bound target the audit checks the actual theorem conclusion up to alpha equivalence, hypotheses, theorem tag and absence of new theory axioms. These checks rely on the existing HOL installation and dependencies. Five of 32 is a count of targets in this release, not a percentage of engineering work.

## Run

Use CONTRACTS.md prerequisites. From the Atlas directory run the following.

- ./verify-package-b checks the frozen manifest and archived Python replay.
- ./contracts-live reruns F3, F2 and F1 with byte comparisons.
- ./hol/package-b-run rebuilds the three theories after the contract prerequisites.
- ./hol/package-b-audit compares the kernel conclusions and produces hol/build/status.json.
- ./hol/package-b-mutation removes a callee and separately replaces the fundamental premise with false. Each test requires failure at its designated check.
- ./package-b-check chains the historical builds and these tests. The recorded run used existing HOL prerequisites.

Next work should combine target 1 with target 10 so that the actual Shen emitter derives the checked call edge. Target 23 then needs to deliver that evidence for each generated row. Preserve the cycle test when changing the representation.
