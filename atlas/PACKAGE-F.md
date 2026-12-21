# Package F · Worklist proofs and a certificate counterexample

[Manifest v6](manifest/v6/targets.json) keeps all 32 statements and dependencies. It binds 24–26 to AgendaF and leaves 27–32 open. Three new targets passed the exact-conclusion audit. The counterexample below explains why a fourth binding would be misleading.

## The actual worklist

[AgendaF](hol/AgendaFScript.sml) uses the same specWF and specOnline from SiteI. For any static datum, startF proves legality of the main key. inputF recovers a matching source row, then rowF combines the structural derivation from Package E with actual parameter pruning, selection and certification. The choice in resultF denotes a witness of these executions. execution_edgesF proves both directions of the correspondence between the successor list and the embedded select and collect executions on legal states.

* **25 · frontier_complete.** A finite branching tree covers the prefix up to the length of the source definition table. At and beyond that depth the driver supplies empty history to row specialization, so all further edges are canonical keys drawn from the finite signature table. Histories themselves can grow without bound. The proof bounds distinct keys.
* **24 · current_driver_productivity.** Termination uses the finite key pool and skips already processed keys. exact_visitF and bundleF recover an actual worklist traversal, the unique result of the embedded main program and the corresponding ordered rows and evidence. No execution witness or configuration limit is assumed.
* **26 · worklist_preserves_invariant.** Pending and completed rows are reachable, completed keys are unique, and the root and every edge from a processed row remain pending or processed. Skip and expansion preserve all of these properties.
* **27 · structural_graphF.** Every successful run has distinct targets, no dangling dispatches, resolved source sites with shared identity across keys, and an entry row at empty history with generated evidence. The remaining requirement is semantic closure under closedB. Structural entry membership alone would allow a vacuous semantic graph. A useful semantic graph must cover the entry obligation.

## The failed semantic rule

The two-row program in [MixedF](hol/MixedFScript.sml) computes the head of a pair. It sends the same static input as a second argument.

```text
main(s, x)      = pick(cons(s, perform(x)), s)
pick(a, unused) = hd(a)
```

The residual call evaluates the effectful pair once, drops the second argument and returns the known head in the callee. mixed_refutationF proves source well-formedness, the embedded onlineV3 execution, the direct tableS links and key injectivity. For every static input and dynamic value, no closedB graph can certify this linked root call.

The equal-arity contract rule cannot handle the dropped column. The pruning rule checks only static equality and admits Nil for the retained argument. The resulting body obligation would equate the failing head of Nil to a literal. This is a limitation of the certificate language under direct linking. It does not establish that every possible lowering fails or that the optimizer changed the result.

## A checked repair

[RepairF](hol/RepairFScript.sml) adds a mixed call rule. It intersects plan6's ordered argument relation with the source shape established by checkC. The callee's recursive obligations range over exactly the vectors satisfying both constraints. mixed_callF proves the local simulation. guardedF and clientsF prove soundness for recursive graphs and finite client dialogues.

[WitnessF](hol/WitnessFScript.sml) embeds all certB proofs into certF and proves closed_embeddingF. It constructs a closed graph for the failing example, proves its entry certificate, and establishes replay equivalence for arbitrary inputs and finite dialogues. This is a HOL4 extension. The live Shen issuer has no new general rule for it yet.

The next step is an explicit successor to 27 using closedF, with a semantic entry obligation, or a proved lowering to existing certB rules. A successor must prove synthesis for arbitrary retained shape contracts and link each generated body to the correct source and residual environments, including escaping closures. The frozen statement still names closedB.

## Verification

Run `./verify-f` for archived checks. Run `./package-f-check` to rebuild the proof chain. With Package E already built, run `./hol/package-f-run` and `./hol/package-f-audit`. Run `./contracts-live` for live projection comparisons. [Recorded results](results/f/) use the four new HOL4 theories rebuilt against the preceding cached prerequisites. The counterexample and its repair are both required audit checks.
