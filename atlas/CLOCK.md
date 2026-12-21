# Heap certificates across different fuel budgets

Run these commands from atlas with HOL4 Trindemossen 2, Holmake, Bash and Python 3.11+ on the path. All replay inputs ship in the archive. No network, Shen installation, Lean or buri checkout is needed for the offline proofs.

```sh
sha256sum --quiet -c SHA256SUMS
./clock-check
./heap-check
```

The first command after the checksum rebuilds the call-depth certificates, constructs both sides of the machine interpretation, checks the decoder and derives one HOL4 equivalence per equation. A fresh HOL process reloads the resulting theories, checks the counts, checks dependencies and rejects open concrete theorems. The second replay covers escaping closures with adaptive clients. Run these sequentially because they write intermediate files.

| Stage | Ordinary rows | Callback rows | Total |
|---|---:|---:|---:|
| F3, online supercompiler specialized to itself | 1,709 | 0 | 1,709 |
| F2, online supercompiler specialized to the system | 1,757 | 0 | 1,757 |
| F1, system specialized to 21 member configurations | 803 | 126 | 929 |
| Total | 4,269 | 126 | 4,395 |

## What a row means

For each ordinary equation, HOL proves a statement of the following form over all variables in its specialization pattern.

```
∀w obs. completes source i fullArgs w obs ⇔ completes residual j dynamicArgs w obs
```

The input arguments are evaluated data. The source and target start from the same arbitrary world. Each side may use its own finite fuel budget. The observation contains the entire ordered event list and either a returned datum or a fault payload. If one side never completes at any budget, neither can the other. Timing, resource consumption, prefixes of diverging executions and the final private heap are outside this observation.

The 126 internal callback rows compare heaps containing procedures that implement a common family of callback approximants. The addresses, capture lists and bodies can differ. These rows require matching initial event lists. The calling code proves the callback obligations at dispatch. All 23 entry theorems quantify over every dynamic input and initial world without requiring a callback hypothesis.

## Why the proof works

1. The call-depth replay proves each row simultaneously by induction. The bridge separately checks all 44 online definitions, 23 system definitions and all residual definitions against MachineTheory.evalK. It resolves each named call by a proved table lookup. It checks the body against the same HOL constant used in the call-depth replay. The machine and call-depth models now both fault with Nil for invalid conditional guards.
2. ClockTheory.bounds connects a call-depth answer at n to actual machine runs. Every completed machine run at depth at most n agrees with it. A completed answer also supplies a threshold above which the machine outcome and final world are fixed. The two implications prevent a proof that succeeds only by choosing too little fuel. The frame condition preserves globals, never decreases the supply and protects previously allocated odd addresses.
3. InlineTheory.immediate checks allocation, argument evaluation, heap lookup and the opened body for an immediately applied capturing lambda. The push and ready_body rules check callbacks passed to the two-argument finish function. Its prefix must leave the heap unchanged. This allows a static capture to disappear without exposing a changed procedure identity through the protocol result. An escaping procedure needs the client proof described in HEAP.md.
4. AtlasRowsTheory.row_sound and ready_sound compose the bounds with each equation. CertifiedTheory groups the results into balanced conjunctions. The three stage entries are also grouped for every member. These are per-stage preservation theorems. PIPELINE.md describes the additional execution, linking and file theorems that connect these stage entries.

## Inlining regression

AtlasRowsTheory.inline_sound proves a unary named call can become a strict local binding at an empty caller environment when the argument and body admit the stated bounds. It covers effectful arguments and uses the callee environment. InlineTestTheory.effectful_inline instantiates the result for every input datum and world. At depth four the call times out while the inlined version completes. At five both complete with one event. The duplicated_argument_refuted theorem rules out the correct single-event observation for the mutant at every depth.

This standalone rule is separate from the 4,395 counted rows. The Atlas replay automatically handles immediate lambdas and the emitted callback convention. Arbitrary new named-function inlining across recursive call boundaries would need additional replay support.

## Inspect the proofs

After ./clock-check, run hol from hol/build.

```sml
load "CertifiedTheory";
load "InlineTestTheory";
AtlasRowsTheory.row_sound;
AtlasRowsTheory.ready_sound;
InlineTestTheory.duplicated_argument_refuted;
CertifiedTheory.fast_1_heap_entry;
List.nth (CONJUNCTS CertifiedTheory.fast_1_heap_rows, 9);
length (CONJUNCTS CertifiedTheory.generator_heap_rows);
```

Use results/clock-replay.log and results/clock-audit.log for the counts. See results/clock-regression.log for direct Shen comparisons, the protocol replay and Erlang proof checks. Python still parses and links the Atlas artifacts. The proof is over the resulting HOL terms. It leaves byte-level source correspondence, the JIT, physical effect handlers, divergent trace equivalence and Raft safety as separate obligations.
