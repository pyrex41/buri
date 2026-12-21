# Capture protection across lifted helpers

The Shen frontend now retains a captured slot before closed-site lifting.
HOL4 proves semantic certificate generation for three classes of rows.
Universal semantic certification of the full online driver remains open.

## A failure in the previous protected frontend

```shen
(main (s x) (lambda z (lambda y (if (q true) (q true) z))))
```

The inner lambda captures z. Its only reference is dead. The outer
lambda is closed, so the frontend lifts it into a shared nullary helper.
The old sharing pass stopped at the outer lambda before inserting the read
that protects the inner capture. Driving then deleted the last reference.

The pre-fix executable failed a two-call identity test on Shen JIT 0.21.
For the earlier HOL Front.sourceD model, GuardBoundary proves elaboration,
actual driver issuance, linking and the alias failure. The modeled source
returns handles 1 and 3, the residual returns 4 twice, and no
WorldBijection relates those pairs. The historical Front model does not
perform helper lifting. The live test checks the lifted case separately.

In base/syntax.shen, n.keep-capture now inserts the read while it still
has access to the nested lambda. n.anchor recognizes a leading read to
avoid inserting it twice. The optimizer still deletes the dead branch.
For the lifted test the residual retains `(lambda y (then z (q true)))`.
The test compares both pre-fix and repaired core and residual structures,
checks F2 output against direct specialization including proof trees,
rejects both unsafe fixtures and exercises the repaired closures.
No failed check selects an alternative implementation.

## Kernel-checked guarantees

The driver is the embedded onlineV2 used in TOTALITY.md. Its proof of
productivity and structural evidence still applies. For semantic results,
read the statements of the following theorems.

| Theorem | What the source must satisfy | Conclusion |
| --- | --- | --- |
| GuardBoundary.lifted_certificate | Main dispatches to a closed nullary helper with an anchored higher-order body | The actual two-row result has both derivations, a link, a complete semantic relation and replay equivalence from the decoded entry points. |
| Pinned.pinned_certificate | A binding of the static main argument encloses an anchored higher-order body over the static and dynamic slots | The actual result has a structural proof, link and decoded replay equivalence for every static datum and dynamic value. |
| KeyReplay.key_certificate | A matching function at any table position, distinct formals, a realizable key and an anchored higher-order body using only dynamic formals | Exact online select result, pruned argument agreement and semantic replay for all argument lists matching that key. |
| KeyReplay.graph_rows | Every well-formed core table | Structural justification for every output row. Semantic evidence follows for rows meeting the dynamic-body condition above. |

The last theorem's dynamic_certificate is an implication. Its hypotheses
can fail for a row. It cannot be used to count all rows as semantically
verified. The two other whole-program theorems derive their certificates
without assuming a successful checker run, matching allocation classes,
an existing proof tree or a proposed residual.

### How to read the proof

1. Anchors.higher allows arbitrary nesting of lambdas, shadowing, indirect
   application, sequencing, effects, quoted values, constant boolean
   branches and variable guards. The HOL shield construction retains one
   lexical read for each capturing lambda. `shield F` builds the protected
   source and `shield T` deletes the statically decided arms.
2. Anchors.by_construction derives the allocation condition from syntax.
   Shield.edit_flex and EmitShield.emit_flex establish the heap relation
   before and after lowering quoted data. The general edit rules also
   cover structural congruence for arbitrary primitives.
3. NoFold and ShieldDrive prove how the real driver handles application,
   sequencing, lambda bodies and branch selection. Lifted proves the
   two consecutive worklist expansions and exact record order.
4. Pinned.literal_partial proves that reconstructing a literal either
   times out without changing state or returns exactly that datum.
   Literal.literal_total supplies eventual completion. This allows
   different fuel costs on the two sides, including nested lists.
5. WorldBijection and Escaping transport observations through injective
   site renaming. A finite client may retain results, compare aliases and
   invoke old handles adaptively. It must respect handle renaming. The
   entry-point theorems start in the initial world.

### Open obligations

The HOL shield operation is a sufficient construction. Shen selects
anchors and private helpers using a different traversal. The executable
fixture comparisons cover two specific layouts. They do not prove a
general correspondence between these traversals. A proof for all sources
must cover arbitrary combinations of pinned slots, shape projections,
constant-folding primitives, recursive and generalized named edges, and
one consistent site mapping across the resulting graph. The full JIT
runtime remains a separate correspondence problem.

## Reproduce

Use the HOL4 and Shen JIT 0.21 setup in WITNESS.md. Run from the Atlas
directory. The extension was rebuilt on the prior prerequisites and all
three theorem audits were rerun. The full historical build was not
repeated from scratch.

| Command | Purpose |
| --- | --- |
| `./shield-check` | Combined build including historical prerequisites |
| `./hol/shield-run && ./hol/shield-audit` | Extension build and audit after total-check |
| `./proof-live && ./witness-stress && ./escape-live` | All projections, growth tests and executable closure regressions |
| `./verify && ./verify-witness` | Archived replay |

See results/shield for logs, negative fixtures (old), the repaired lifted
example (nested) and the indirect client example (pinned). The baseline
input digest for syntax.shen was updated after regenerating online.core
and system.core and comparing both byte for byte. The earlier replay of
7,950 equations and the projection chain audit are separate from the
new semantic proofs.
