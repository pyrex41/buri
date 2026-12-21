# Executable closure semantics and specialization replay

## What changed

Specializing a captured value uncovered a behavior change in Shen/JIT 0.21. Take a factory that returns a function adding its argument to a captured value. Evaluate the factory twice at the same call site and compare the returned functions. With a capture, the functions have different identities. Replacing the only capture with 7 turned the body into a closed lambda, and both calls then returned the same function. A test written as two separate call sites missed this because the JIT could inline two copies of the lambda.

The Shen front end in base/syntax.shen now preserves a lexical binding for potentially escaping lambdas. It identifies a free variable and wraps the lambda in an immediately applied binder for that variable. The driver keeps the binder dynamic. Immediate lambda operators and arguments used only as operators can skip this treatment. The identity example in hol/closures.shen compares the original untransformed factory with generated code at a repeated call site. Both now return distinct functions. This fixes the observed regression. A general proof that the transformation preserves all observable identities across dead branches, duplicated sites and JIT inlining is still open.

## Run

From atlas, use a trusted HOL4 Trindemossen 2 installation with Holmake on PATH, Python 3.11+, Bash and sha256sum. The sources and captured stage outputs are included. Run the manifest check before regeneration.

```sh
sha256sum --quiet -c SHA256SUMS
./hol-check
./deep-check
```

For live reproduction, use the existing bootstrap or set JIT_ROOT to a built Shen/JIT 0.21 tree. The capture step regenerates the projections and requires the emitted .kl, .shen and .cert files to match the shipped members before copying .ir files. If changing the optimizer intentionally, rebuild the five profiles with ./compile first. The LIVE mode also compares contract expectations with the JIT, runs both closure applications and checks the Raft election.

```sh
./capture
LIVE=1 ./deep-check
./prove
```

The last command runs the separate Lean and Lynx suite with the prerequisites in PROOFS.md. The original replay and new evaluator use different clocks. Run both checks. The first rebuilds the recursive specialization proof. The second rebuilds the executable interpreter, syntax decoder, closure proofs and operational tests.

## Claims checked by HOL4

| Component | Claim |
|---|---|
| hol/SpecializeScript.sml | A signed integer inside the exact 62-bit range round-trips through a 62-bit word. Checked addition, subtraction and multiplication return a fault on overflow. The original 4,395 specialization equations replay with these operations. |
| hol/MachineScript.sml | Fuel-clocked evaluation of the Nova core and an extended KLambda fragment. Explicit lexical environments, closure heap, global cells, traces and catchable faults. Capturing allocations have distinct IDs. Empty captures at a given site reuse an ID. The application and forcing lemmas use the stored environment. |
| hol/LiteralScript.sml | For every datum, expanding it to a constructor expression eventually returns it unchanged in every program, environment and world. The bound depends only on the datum and every larger bound suffices. |
| hol/Decode.sml | For each of 29 linked programs, applying decodeK to the imported residual syntax equals the imported emitted syntax. The 4,890 definitions include the original 4,395 plus three example compilers and their three residuals. A forged effect in the emitted tree fails the equation. |
| hol/ClosureProof.sml | For every input x and every syntax depth, the escaping-closure example agrees with its compiled residual on status, result and ordered effects. At depth 20 and above it emits x once and returns [x 10]. A separate theorem checks that two calls to the specialized factory yield unequal closures for every input at depth 32. |
| hol/RaftProof.sml | Four concrete evaluations, covering plan and election on both the source and first fast member. The initial election records [2 1 1 0 [] 0], then [0], then [1 0 [2 1 1 0 0]]. |

Inspect the resulting theorems in a HOL session from hol/build/deep.

```sml
load "DeepReplayTheory";
load "LiteralTheory";
DeepReplayTheory.closure_all_depths;
DeepReplayTheory.closure_result;
DeepReplayTheory.specialized_fresh;
DeepReplayTheory.fast_1_decoded;
DeepReplayTheory.election_residual;
LiteralTheory.literal_total;
```

## Trust boundary

The executable evaluator represents functions by heap references and supports nested, stored, returned, passed and curried lambdas, thunks, lexical shadowing, named recursion, strict evaluation, exceptions, global set/value and ordered perform requests. Named functions inhabit an immutable table. A closure ID uses its program-local site for closed functions and a fresh odd number for capturing functions. Each run starts with an empty heap. Observations project away the final heap. See HEAP.md for the subsequent proof relating heaps and adaptive calls.

The first replay still uses a dedicated callback argument. The deep evaluator is separate. The new decoder checks the linked syntax between the captured specialization result and emitted KLambda. Python still parses bytes, maps names and literals to identifiers, resolves edge keys using certificate order and assigns lambda sites. Reading the .ir file also assumes that the saved bytes represent the actual result of generation. PIPELINE.md describes how the later stage replay verifies the returned IR values and the rendered KLambda and Shen files. Arbitrary source correspondence remains open. The later ./clock-check replay transports all 4,395 Atlas equations into this evaluator for completed observations. See CLOCK.md.

The machine covers the expression forms admitted by base/syntax.shen plus selected KLambda forms. It lacks IEEE doubles and division, full string and exception representations, mutable vectors, dynamic definition loading, eval-kl, streams, FFI and isolate scheduling. It abstracts perform as an ordered log with response 0. Effects do not prove actual storage or networking. The 23 live contracts test individual behaviors. The upstream differential suite tests Shen/JIT independently. Neither establishes general runtime equivalence.

The JIT text reader produced a floating value for the direct minimum integer token in boundary testing. The live minimum, underflow and product cases construct that integer by subtracting one from -2305843009213693951. The HOL arithmetic model begins with integer values and does not model that lexical conversion.
