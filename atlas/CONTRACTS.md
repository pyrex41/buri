# Shen contracts and replay

Read [COVERAGE.md](COVERAGE.md) for exact scope and remaining proofs. The first concrete result handles the counterexample in [SHAPE.md](SHAPE.md) and its extension through any finite chain of nonshadowing fresh closures. The general expression checker and call rule also work independently of that example.

## Try the proof language

Load contracts/language.shen followed by contracts/search.shen in Shen/JIT. Contracts reuse the specializer's hole, q and shape vocabulary. An environment is a first-match association list. This example knows the result but must retain an event.

```shen
(let C [[s [q 40]] [x hole]]
     E [hd [cons s [perform x]]]
     D (ct.prove C E)
  [(ct.check C E [q 40] D) (ct.quiet D)])
```

The result is [true false]. The language deliberately separates a successful result's shape from permission to erase its computation.

| Proof | Meaning |
|---|---|
| [use X P] | Read X at the contract P in the context |
| [give V] | Quote V with exact result |
| [build cons A B] or [build more A B] | Construct a pair or argument spine, preserving order |
| [emit A] | Perform an event with unknown result |
| [project hd P Q A] or [project tl P Q A] | Select from a proven pair with components P and Q |
| [weaken A] | Forget the result shape while retaining the code |

ct.prove synthesizes the direct proof. Weakening is explicit. ct.code reconstructs the source, ct.post computes its claim and ct.check checks both. ct.edge checks the complete unary spine and ct.close walks fresh captures, checking binder, path, coverage and deletion permissions. ct.issue recognizes the current two-row call layout. Unsupported forms raise errors. No specializer retry or substitution of source code is used.

contracts/cases.shen runs the generated compiler, produces the .ct sidecar, compares against direct specialization and invokes the escaped result. The sidecar is produced by Shen after specialization. The underlying online program remains unchanged. Look in results/contracts/out for the classified source, residual IR, driver proof tree, contract, generated code and traces.

## Trust boundary

- contracts/laws.shen uses ANVIL to verify reconstruction, known-head and suspended reconstruction over its algebraic model. The manifest is rechecked. These inductions do not serve as HOL axioms.
- contracts/intro.shen uses THORN to prove the nested product for an entire singleton argument spine. hol/trace.py extracts the five constructor steps. ContractReplay.thorn_spine replays them against a fixed HOL goal. This tests the THORN bridge separately from the semantic induction.
- hol/ContractScript.sml defines the executable HOL checker and proves checker_sound. The checker matches typed expression evidence, code and postcondition. ContractCall and ContractCapture supply relational proofs. GenerateContract derives evidence from a declarative grammar. The whole graph is not decided by this small expression checker.
- hol/contractdata.py translates actual sidecars and driver files into typed terms, using one symbol map per example. It checks the envelope and source paths. HOL checks the resulting closed terms against the fixed family, including both proof trees, argument and leaf evidence and embedded driver execution. The Python parser and Shen checker have no general correspondence proof yet. The kernel checks the statements over imported terms. It does not authenticate file bytes.
- For the embedded theorem the fixed program is main(s,x) calling f(cons(s,perform(x))). Function f(a) returns hd(a) under zero or more fresh unary closures. The binder list must exclude a. Input and output capture bodies are related by reads_chain. Numeric sites are indexed by depth and the target uses fresh local slots. The proof uses the HOL machine's replay observations. It makes no native runtime claim.

## Reproduce

Use the prerequisites in WITNESS.md and SHAPE.md. Tested with Shen/JIT 0.21, ANVIL a17782c0d2dacae95c125210954a0fb2cc1e7915 with THORN, and HOL4 Trindemossen 2. Set JIT_ROOT to the built Shen/JIT checkout and ANVIL to the executable.

- ./verify-contracts runs archived Python checks and prepares the contract terms. It does not run HOL.
- ./contracts-proofs runs Shen tests, ANVIL verification and manifest replay, a wrong-law mutation, and fresh THORN trace comparison.
- ./contracts-live runs F3 through F1, checks effects and identity, independently replays 9,667 equations across 51 artifacts and compares the generated files to the archive.
- After the shape prerequisites, run ./hol/contracts-run && ./hol/contracts-audit && ./hol/contracts-mutation to rebuild all eight theories, audit the named results and require rejection of the altered projection.
- ./contracts-check includes the historical build chain. The recorded run used existing HOL prerequisites and rebuilt the eight new theories. The tools and compiled HOL cache are excluded from the archive.
