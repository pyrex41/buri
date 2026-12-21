# Atlas proof roadmap

[Manifest v14](manifest/v14/targets.json) migrates only #27 after the F13 raw policy counterexample. [F14](PACKAGE-F14.md) proves public driver admission, structural closure, and row alignment for a fragment. General alignment and Shen runtime correspondence are open.

## What counts as done

Freeze the source language, the observables, and the exact online program before measuring coverage. The first finish line is the classified allocation-aware Atlas core. The second is source Shen through the target runtime. They require different theorems.

For the first finish line, prove the following **target**, still open, with no certificate, termination, graph, site, or successful execution premise.

```text
∀ P s. WellFormedCore P ⇒
  ∃ R D. (∀ out. Online P s out ⇔ out = (R,D)) ∧
         Check P s R D ∧
         ∀ x client observation.
           Replay P [s,x] client observation ⇔ Replay R [x] client observation
```

Here D must be the evidence actually emitted or mechanically reconstructed by the specified issuer. Check must bind P, s, R, and D together. Replay includes finite sequences of subsequent applications to escaped closures. Explicitly define event traces, faults, observable identity and divergence before claiming a stronger contextual or infinite-trace result. Never equate evaluation clocks across optimizations. No retry, unoptimized substitution, or hypothesis that the generated certificate checks.

## Current boundary

| Result | Quantifiers and remaining restriction |
|---|---|
| Contract.checker_sound | Every accepted expression proof in a satisfying environment, any clock and world. A successful evaluation satisfies its promised shape. Separate relational rules handle effects and faults. |
| GenerateContract.proof_exists | Every declaratively derivable expression has checker evidence with the same deletion permission. This is an existence proof. SolveA.executable_synthesis now proves the typed Shen search computes a checked witness. |
| GenerateContract.general_call | Any derivable retained unary argument, including effects, a covered nonshadowing capture stack and quiet exact body. Builds passC and sealC for singleton tables. Both sides evaluate the same argument in the same environment. |
| ContractCall.call_clients | Equal-arity checked argument spines and related bodies imply replay equivalence under closed6. This is a call rule with premises. ContractGraph now supplies the recursive rule in certB. |
| IssuedContract.issuanceC | Exact embedded onlineV3 output and replay equivalence for two fixed rows, all s and x, zero or more nonshadowing captures around hd a. No supplied graph. OnlineContract.source_sitesC and sitesC cover presence and distinctness by depth. ContractReplay.reads_chain relates the encoded bodies to machine syntax. |
| BridgeShape.issuanceS | Separate unbounded grammar of literals, events, closures and restricted calls. This grammar and the new packet family have separate inductions. Their arbitrary combinations remain open. |
| ContractReplay.saved_bundle and nested_bundle | The two generated artifacts match the family and satisfy the checked call and capture predicates. Concrete file import is outside the kernel. |

The old target with cert6 alone is refuted by ShapeWire.refute6. The zero-capture instance above handles that example through the stronger call rule. Keep the refutation in CI. An existence proof for a different graph cannot repair a missing inference rule.

## Proof dependencies and exit tests

G1 through G9 are the original milestones. The frozen manifest tracks current proof status. Each gate closes only with a kernel-checked theorem for its full quantifier range. Regression examples below are ways to disprove a design early.

| Gate | Depends on | Required theorem | First regression |
|---|---|---|---|
| G1. Executable evidence (typed embedding proved) | Current expression checker | For all well-scoped contract expressions, executable Shen synthesis succeeds on the specified derivable inputs and returns checker evidence. Define when weakening is chosen. Prove decoding and symbol interning preserve syntax and identity. | Nested hd/tl, weakened subterm, forged binder and wrong static value |
| G2. Recursive contract rule (proved for equal values) | Current call and capture rules | Define a single recursive judgment indexed by preconditions on both environments. Prove its guarded fundamental theorem over the closure heap, including call, back edge and escaped client application. Show old rules embed. | Two mutually recursive functions that both require a known head |
| G3. Argument reconstruction (proved under column premises) | G1, G2 | For every arity and key, derive the selected environment relation from evaluated arguments. Transport it through widening, folding and pruning. Preserve left-to-right events, fault order and aliasing. Delete only proven quiet computations. | Drop a static middle column next to two effects and a fault |
| G4. Closures and sites | G2 | Derive capture environments for arbitrary free variables, lexical shadowing, reused closures, fresh and shared allocation, indirect calls and recursive bodies. Extend the world bijection at allocation. Decode each emitted path to its source site with collision freedom across keys. | Same site under two keys plus two fresh allocations and a returned callback |
| G5. Local driving | G1–G4 | Simultaneous induction over source terms and argument lists at every legal key and history. Cover variable, quote, every primitive and arity, both branch outcomes, event, closure, indirect and direct call, empty and nonempty argument lists. Prove inline and constant rules with unequal clocks. Derive row evidence and exactly the outgoing obligations from syntax. | Branch with an unreachable fault and an effectful inlined call |
| G6. Worklist closure | G3–G5 | Re-establish productivity and finite frontier for the same allocation-aware driver version. Show every emitted edge resolves to a unique compatible row, every required site survives, and all local derivations assemble into a closed graph. Include generalization that redirects old edges. | Growing recursive key and a diamond sharing an escaped closure |
| G7. Unconditional issuance | G5, G6 | Compose the target above for the actual embedded issuer. Derive all side conditions from WellFormedCore. Audit the final statement and dependency tags. | Remove an edge or swap a site in a real emitted graph |
| G8. Self-application | G7 | Prove the interpreter and online specializer satisfy WellFormedCore and generated programs remain admissible. Instantiate the theorem at F1, F2 and F3. Prove exact generated syntax separately where byte identity is claimed. | Generate a compiler using F3 and compare its F1 to direct specialization |
| G9. Runtime and source | G7, G8 | Connect the source classifier, KLambda evaluation, concrete numerics, runtime allocation and effect handlers to the same observations. Compose with buri at an agreed semantics version. Prove separate backend and distributed trace refinements before extending the claim to native execution or Raft. | Overflow, aliasing across calls, WAL failure and restart |

## Where to spend the next proof effort

The recursive packet regression and Package B are now proved in [PACKAGE-B.md](PACKAGE-B.md). The stronger call rule currently uses equal values across the boundary. [Packages A and C](PACKAGES-AC.md) now connect the typed solver, argument reconstruction and pruning. Package D proves capture filtering, structural allocation, aliasing and indirect application. Execution inversion establishes source membership for live sites in successful online runs. Package E proves structural generation for individual rows. Package F still needs to discharge every semantic child and body premise when assembling the closed graph.

Use the constructors in hol/Grammar.sml as an initial checklist. Reconcile them with the actual allocation-aware input language before closing G5. In particular, indirect calls and allocation annotations must have explicit syntax or a proved lowering. Earlier onlineV2 termination results need an explicit transport proof. A passing benchmark or a count of checked rows cannot establish any of these universal gates.
