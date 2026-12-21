# Overflow-free embedding and row proofs from syntax

The current [driver](base/online.shen) uses 45 functions. The [audit](results/productivity-audit.log) reloads 120 named HOL4 results, including the 41 local termination theorems. No online theorem uses the older conservative publication policy. The path frontier described in [ONLINE.md](ONLINE.md) remains in the driver. At that frontier the compiler specializes all-dynamic keys and still produces a graph.

## What changed in the whistle

The previous implementation counted every node of a quoted pair with checked 62-bit arithmetic. A tree of cost 2^61 − 1 with one additional parent and a Nil sibling caused the next addition to fault. That fault could reach drive.

The new implementation stores a saturated size. Write C = 2^60 − 1. Each child has weight at most C. The intermediate sum is at most 2C, and adding one gives at most 2^61 − 1, the largest signed 62-bit positive integer. Only then does clamp-weight cap the result at C. The cap applies to the size hint alone. It never truncates a value or a key, discards a pending configuration or returns the source program.

[Keys](hol/Keys.sml) proves capped_children, clamp_ok and weight_ok. For every finite datum the embedded code succeeds with the minimum of its unbounded mathematical cost and C. The overflow_regression theorem executes the previous failing call shape through drive for every subtree and every prior literal and proves a successful return. No weight bound remains in eligible, ancestor, whistle_ok or embed_ok.

[Embedding](hol/Embedding.sml) defines home independently of weight. The rules are equality, signed numeric growth, diving into either child and componentwise embedding. home_size proves that embedding implies nondecreasing cost. Monotonicity of the cap rules out a false rejection. embed_exact proves the actual embedded function returns precisely the Boolean for home on every pair of data. Saturation can cause additional comparisons. It cannot change the answer.

## How syntax yields a per-key theorem

The main result is generated_heap in [RowMachine](hol/RowMachineScript.sml). Choose any generated key and a list of values covered by its patterns. Under the structural certificate and table conditions below, the source call and decoded residual call on the pruned arguments admit exactly the same completed observations for every initial machine world. These observations contain the ordered events and returned value or fault. Evaluation depths can differ. This result makes no bound on machine resources.

1. [SymbolicRows](hol/SymbolicRowsScript.sml) checks a finite derivation over the source formals paired with key patterns. A row must have the expected arity, source body, residual parameters and linked body. The collector must see the declared dependencies. Recursive edges must use a listed key and resolve to its target. A symbolic proof is independent of the runtime input values. realize_zip and template_sound instantiate it for every covered list, including shadowed lookups. These are inductive certificate rules. There is no automatic proof search for every generator output.
2. [SyntaxRows](hol/SyntaxRowsScript.sml) derives the one-step relation from those syntax rules. Ordinary expressions must agree. Calls are proved by reasoning about their argument lists and continuations. A static slot can disappear only with a pure, successful value derivation. A kept argument runs in order even if the callee ignores it. The rules support variable materialization, constants, primitive folding, static and dynamic branches, sequencing, effects, views, selected shape arguments, and recursive named calls. Negative theorems exclude an unlisted dependency, an incorrect destination and erasure of a perform expression.
3. [AllKeys](hol/AllKeysScript.sml) uses closure of the worklist output and induction on call depth. At depth zero both sides time out. At a successor, each dependency already agrees at the previous depth. This covers cycles without assuming any source function terminates. checked_keys and checked_entry instantiate the result without semantic row premises.
4. [RowMachine](hol/RowMachineScript.sml) checks variable scope, allowed operations, argument spines, arities and table lookups. expression_model and machine_rows derive the correspondence to the source machine and the decoded target. generated_heap combines these facts with the syntax proof. Callers supply the structural premises and a matching entry, with no assumed normal predicate, arbitrary oracle equality, per-row law or equivalence premise.

## Executed examples and release evidence

[LoopRows](hol/LoopRowsScript.sml) proves the exact output of the embedded online compiler for a recursive family with an arbitrary static datum. It checks a back edge, substitution and removal of one argument. [LoopMachine](hol/LoopMachineScript.sml) derives recursive_by_syntax for all inputs and starting worlds. The new argument uses the generated syntax and does not invoke the hand proof of recursive equivalence.

[EffectRows](hol/EffectRowsScript.sml) specializes a function that performs its static argument. send_by_syntax derives source and target equivalence. send_observation proves the decoded machine appends exactly one event to the existing history and returns zero. The event payload is arbitrary.

The separate [release replay](CLOCK.md) checks 4,395 equations across F3, F2 and 21 F1 members. Those concrete proofs include 126 callback rows. The [stage replay](PIPELINE.md) checks the exact emitted programs. The new symbolic calculus has been instantiated on the two families above. It does not yet cover the full release graph. In particular, lambdas, indirect calls, arbitrary closure identity, global mutation, traps and some shape refinements need additional rules. The scoped grammar excludes unsupported forms from generated_heap.

## Productivity boundary

[Progress](hol/Progress.sml) proves eventual non-timeout answers for 41 local functions by unfolding the embedded code. [Measure](hol/MeasureScript.sml) allows explicit faults in that statement. [Productive](hol/ProductiveScript.sml) proves successful driving for safe expressions and worklist completion given enabled rows, a closed reachable set, valid scans and a finite signature frontier. The theorem still needs binding, primitive and key eligibility evidence. Coverage of all accepted frontend programs by these conditions and automatic production of the symbolic certificates remain open.

## Reproduction

Use HOL4 Trindemossen 2 with hol and Holmake on PATH. Run the scripts sequentially from Atlas. A clean stage replay takes tens of minutes.

```sh
sha256sum --quiet -c SHA256SUMS
./verify
./stage-check
./productivity-check
```

For live regeneration set JIT_ROOT to the shen-jit checkout containing build/shen-jit. Run these before the proof commands when regenerating artifacts. The release capture compares the generated F1 files to the shipped profiles. The example refresh rebuilds the auxiliary closure compilers against the current driver.

```sh
./capture
./refresh-examples
./online-test
```

The separate apps under base use their own generation scripts. Run base/pipeline, base/separate, base/verify, base/raft/build and base/raft/projections with an absolute JIT_ROOT and Erlang tools on PATH. Small recursive apps can reach the dynamic frontier without a separate fold event. Their stage.recursive check requires a generalized back edge with exactly the same key. The generator and compiler checks still require both generalization and fold events.
