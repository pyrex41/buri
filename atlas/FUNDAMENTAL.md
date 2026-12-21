# Atlas v4 — generated bodies and recursive closures

## The kernel result

KeyBody4.every_body covers any Machine expression a and recursive function table p with bound free variables. Given formals xs, patterns ps and residual inputs ds, assume matching arities and restore ps ds = SOME vs. The following calls produce exactly the same sets of completed histories for every finite adaptive client.

- Run a under ZIP (xs,vs) in p.
- Run gen4 (facts4 xs ps) a under ZIP (prune ps xs,ds) in program4 p.

Both begin with the initial world. Each client request can inspect the prior observations, retain handles, reuse an old alias or invoke a newly returned closure. The proof uses arbitrary clocks on the two sides. It assumes no recursion bound and requires no supplied proof of a body. It does not guarantee that a given program terminates. An infinite stream of effects during a single diverging call is outside replay.

Fundamental4.fundamental4 also starts in related existing heaps. The relation pairs equal handles and allows different captured environments and bodies. This is the stronger aligned-address invariant of Heap.worlds, with reserved sites preserved by the generator. The v3 relation for arbitrary renumberings remains separate.

## Construction

1. Body.gen4 specializes static variables, masks shadowed bindings, selects known literal and variable guards and descends through every Machine constructor. The source lambda's free variables determine the allocation class before optimization. A fresh lambda becomes a Local binding of zero and a Lam whose body reads that marker before its computation. The emitted Shen backend uses KLambda let and do. This removes the v3 wrapper closure.
2. Slots4.wrap_certificate proves that each saved environment provides all the bindings the generated body will read. It covers thunks and unary closures, including complete loss of live captures. Admin proves that the marker steps allow different execution depths. It also supplies fault-handler compatibility.
3. Guarded.cert4 is a finite structural derivation with graph references on named calls. guarded4 uses clock induction for reentry and named recursion, with a structural induction for optimizations at equal depth. clients4 extends this to finite dialogues. BackEdge4 handles a removed leading static argument with an arbitrary remaining argument computation.
4. Fundamental4.generate_certificate derives the judgment by syntax induction. close_recursion closes the whole mapped function table at once. program4 runs gen4 with empty static facts on each named definition, retaining its arity. KeyBody4 applies arbitrary matching keys to the chosen body, including nested shaped pairs, and proves the required binding facts.

## A live, arity-changing recursive graph

The recur demo specializes 40 through mutually recursive even and odd functions. Each returns a closure that returns another closure. Both recursive edges lose their leading argument. hol/recur4.py imports the archived source core and actual emitted KL as closed expression data. It assigns site numbers by occurrence within each mapped function. Recur4.actual_escape proves equality of histories for every dynamic input and every finite client, including the pruned recursive calls. Mutating 40 to 41 under a returned lambda breaks tables4. The importer and correspondence of names and physical sites to the modeled syntax are outside the kernel.

## Scope and reproduction

The open theorem is that every graph issued by the self-applicable Shen driver satisfies cert4. The universal generator proof is for gen4. Shen also propagates primitive results, chooses graph targets by online generalization and folding, changes recursive signatures and lifts shared sites. A general proof must derive those rule instances from each driver step and connect the frontend and emitted site mapping. The concrete recursion theorem checks one such graph. The independent Python replay covers the archived suite and does not prove universal issuance.

Use the tool setup in WITNESS.md. Run from the Atlas root.

- `./verify-v4` replays 8,810 archived equations and rejection tests with Python.
- `./v4-live` executes self-application, checks all 21 deployment plans against earlier profiles, tests seven examples and compares artifacts byte for byte. See results/v4/live.log.
- With v3 HOL prerequisites built, run `./hol/v4-run && ./hol/v4-audit && ./hol/v4-mutation`. The audit covers 42 named theorems plus the rule, induction and cases theorems for cert4.
- `./v4-check` includes the historical prerequisite builds. Failure stops the run. No alternative generator or optimization retry is used.
