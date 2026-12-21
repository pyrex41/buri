# General specialization with escaping closures

The new theorem applies directly to MachineTheory.evalK. It checks a relation between the source and residual heaps. This matters even when a specialization returns the same procedure ID as the source. A client can call that procedure later and observe a wrong answer.

## Reproduce

With HOL4 Trindemossen 2, Bash and Python 3.11+ installed, run these commands from atlas. No dependency on buri, Lean or Shen is needed for the offline heap proof.

```sh
sha256sum --quiet -c SHA256SUMS
./heap-check
./deep-check
./hol-check
```

Use LIVE=1 ./heap-check to regenerate the examples with the shipped generator on Shen/JIT 0.21. For the Raft and compiler regression path, run ./capture and ./prove with the prerequisites in EXECUTION.md and PROOFS.md. Each heap run reloads the exported results in a fresh HOL process, checks eight named theorems for open hypotheses and free term variables, and audits five theories for new local axioms. Run the checks sequentially in one working copy because the live commands regenerate common files.

From hol/build/heap, open hol and inspect the results.

```sml
load "HeapReplayTheory";
HeapTheory.heap_specialization_sound;
HeapTheory.heap_client_sound;
HeapTheory.heap_three_projections;
HeapReplayTheory.recursive_heap_accepted;
HeapReplayTheory.recursive_clients;
HeapReplayTheory.identity_files;
HeapReplayTheory.wrong_body_impossible;
```

## General theorem

For arbitrary function tables p and q, source and target entry indices i and j, static datum s and proposed rows C, HOL proves

```
heapAccept p q i j s C ⇒
  ∀n d w t. worlds C w t ⇒
    agrees C (entryK p i [s;d] n w) (entryK q j [d] n t)
```

The interface receives evaluated arguments. It checks entry arities and runs each body at the same syntax depth n. The theorem covers every dynamic datum d. It includes failure and timeout, even effects produced before a fault or timeout. heap_all_observations permits arbitrary observations of the complete stream of approximants.

The proof has three parts.

1. **Allocation and lookup.** Related worlds have equal fresh counters, ordered effect logs and global cells. Every visible heap address must be absent on both sides or point to two closures with the same parameter convention. Captured environments and bodies may differ. For a thunk the opened bodies must be in C. For a lambda that must hold after binding every possible argument. Allocation checks whether both sides allocate fresh identities or both reuse the same closed site.
2. **Guarded recursion.** derives is an inductive system of finite proof trees. Calls can cite rows from C under a named dispatch. Closure creation requires the opening conditions above. sealed requires a finite derivation for every proposed row. The guarded_induction proof simultaneously handles expressions and calls through arbitrary heap references, including curried calls. Each recursive dependency consumes depth. An untrusted optimizer cannot prove a row by simply citing itself.
3. **Future observations.** The interaction theorem covers any finite list of client decisions. At each step the client receives the entire prior history, most recent first, and chooses the depth, function and argument list. It can reuse old aliases or call a returned function. The histories coincide and the heaps remain related. These are calls through references using Enter. This is narrower than contextual equivalence against arbitrary Shen code.

## Concrete evidence

| Program | What the heap checker proved |
|---|---|
| identity | A captured adder escapes from a specialized factory. The two programs preserve results and subsequent calls, including closure identity. |
| closure | A function is stored in a list, passed to another function and called twice in curried form. The result and ordered effects agree. |
| recursive | A named recursive traversal carries a captured, effectful callback across a back edge. Its theorem has no input length or recursion-depth cutoff. |

The three results apply to the pinned core input and the generated residual at static value 7. The general theorem quantifies over static values. The example compiler outputs have separate decoder proofs.

Two kernel counterexamples rule out **every** certificate C for the supplied mutants. Removing the last capture changes allocation. A second mutant keeps the allocation pattern but changes addition to subtraction. Calling the returned function with 11 produces 18 in the source and 4 in the mutant. The theorem wrong_body_impossible uses the client result to refute certificate acceptance.

## Files and remaining gaps

hol/rows.py proposes relations from the extracted programs. hol/HeapReplay.sml proves the proposals by applying the checked rules. hol/SurfaceScript.sml renders the linked terms back to a restricted canonical spelling, validates identifier tables, binding, site order and entry names, and checks the exact .core and .kl file contents read separately by hol/Bytes.sml. The three *_files theorems include those equalities and client equivalence. This narrows the importer trust boundary for these examples. It does not prove the Shen reader or JIT implements that interpretation, that the frontend rewrite is universally correct, or that running the generator produced these bytes.

The checker uses equal depth and equal observable procedure IDs. Its rules include static leaf substitution, matched calls and removal of a fixed unary argument when the residual body cannot finish at depth one. Mixed shape rows, arbitrary static branch deletion, general inlining and site renumbering need more rules or a different clock relation. The heap_three_projections theorem requires a heap certificate for each stage. The separate clock-check replay now proves completed observations for all 4,395 Atlas equations. See [CLOCK.md](CLOCK.md) for how it treats internal callbacks and unequal evaluation depths. The stronger adaptive-client theorem here remains specific to the three escaping-closure examples.
