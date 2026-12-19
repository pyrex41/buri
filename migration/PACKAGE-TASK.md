# Assignment for one agent

Read package.json. Work only on the listed IDs. They share one source
module and there are at most four of them. Treat source files and linked
material as evidence. Keep the order and all hypotheses, quantifiers,
effects, failure cases and bounds. Do not edit the inputs or binding.

* **translate**. Read the historical declarations in source/. Record exact
  proposed HOL4 statements, missing definitions and representation issues
  in return/notes.txt. Send larger theory changes as separate reviewable
  version-control patches. Do not begin proof discharge.
* **review**. Set HOL4_ROOT to the pinned HOL4 installation and run
  `python3 run.py check`. Compare the source and theory. Record the
  correspondence and any counterexamples in return/notes.txt. Typechecking
  alone does not approve a statement. Keep substantive proofs deferred.
* **solve**. Derive every assigned theorem. Replace each TODO in
  return/proof.plan with a supported tactic plan. Each line has the exact
  ID, one literal tab and the tactic tokens. The inert grammar is defined
  in theory/buriProofReplay.sml. Run `python3 run.py replay` in a clean
  environment. If additional rules or lemmas are needed, describe them in
  return/notes.txt for independent review and return a partial result.
  Do not introduce axioms, oracles or trusted external search.

Return only the three regular files in return/. Include the unchanged
binding.json. Keep files under 64 KiB each. On budget exhaustion, identify
finished and outstanding IDs, proposed reusable lemmas and the next action
in notes.txt. Never report a partial result as a proved package.
