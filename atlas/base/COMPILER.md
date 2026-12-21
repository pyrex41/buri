# Forge Nova • Compiler guide

One online supercompiler specializes its own program. The same source implements driving, homeomorphic embedding, constructor generalization, and folding at every stage. No annotated mix pass is used. The host is Shen/JIT 0.21. The compiler is a program written as Shen expression data, linked to KLambda.

## Try the closed apps

Unpack and change into nova. The included executables target Linux x86-64 with glibc. They contain closed Shen/JIT images that compile bytecode to native code on first use.

```sh
sha256sum -c out/SHA256SUMS
./out/gate apps/ok.tsv
./out/gate apps/bad.tsv   # exits 1
./out/quote 0 250 12500
./out/ledger 2 3 60
```

On a Mac with Docker Desktop, an alternative for running the supplied Linux binaries is to mount this directory in an amd64 container. The container route was not tested here.

```sh
docker run --rm --platform linux/amd64 -v "$PWD:/nova:ro" -w /nova debian:trixie-slim ./out/quote 250
```

**Gate** takes one HTTP status and one nonnegative integer latency in milliseconds per line, separated by whitespace. It requires at least 20 samples, at most 1% HTTP 5xx and at most 5% over 500 ms. The boundary is inclusive. Exit 0 means pass, 1 means a failed budget or insufficient evidence, and 2 means an input error. This demo buffers the file in memory. The fixture apps/ok.tsv has one slow row out of 20. Replacing that response with a 503 fails the error budget.

**Quote** computes a sample usage tariff in cents. The $19 base includes 100 units, then the next 900 cost 4 cents each, the next 9,000 cost 2 cents each, and the rest cost 1 cent each. At 250 units the total is $25. Each argument is a separate quote.

**Ledger** runs a tiny instruction language over entries. The supplied program doubles each entry, adds 3, caps the result at 100 and sums. Inputs 2, 3, 60 produce 7 + 9 + 100 = 116. Open out/ledger.kl to see the straight-line arithmetic in the loop's helpers. apps/compile.shen is the place to change the instructions.

## Rebuild and change a policy

Use Linux x86-64 with GCC, make, curl, git, coreutils and Python 3.11+ with venv/pip, util-linux and Erlang/OTP 27 including erl and erlc. Run ./bootstrap then ./check. Bootstrap installs dependencies under .tools. This run used separately provisioned copies of the pinned dependencies. The bootstrap script was syntax checked. Set JIT_ROOT and PYTHON to absolute paths to reuse a built Shen/JIT checkout and Python with hegeltest 0.6.1. Rebuilding overwrites out and requires a single writer. Runtime license notices are in licenses/.

The generated compilers can consume new policies without loading the driver or compiler generator. The following commands use the supplied compiler loaders and a built Shen/JIT. They preserve the original apps.

```sh
# Min samples, max error basis points, slow threshold ms, max slow basis points
./replan gate 20 100 700 0
./out/custom-gate apps/ok.tsv
# Base cents, free units, first paid band width, band cents, remainder cents
./replan quote 1000 10 90 5 1
./out/custom-quote 30 150
```

The revised gate counts zero slow requests. The two revised quotes are $11 and $15. Edit apps/plans.shen and run ./pipeline for more complex plans.

## Where self-application happens

Let S be the 42-definition program returned by n.online. The syntax expander in syntax.shen handles list literals and projections. emit.shen assigns names, replaces graph edges with calls, erases view metadata, and installs KLambda. It performs no specialization. The fixed interface binds the first argument of main and leaves the second dynamic. Other binding decisions are computed during driving.

| Projection | Equation | Evidence |
|---|---|---|
| Third | G = S(S, S) | f3.shen and out/generator.kl |
| Second | C = G(I), checked against S(S, I) | f2.shen and out/gate-compiler.kl |
| First | R = C(P), checked against S(I, P) | f1.shen and out/gate.kl |

./pipeline runs the three stages in different Shen/JIT processes. Only stage three loads online.shen. ./verify replays direct calls and compares the unlinked residual data including structural keys. ./separate goes further. It builds a closed generator with a fourth interpreter supplied in apps/ledger.shen. The generator writes compiler data. A closed compiler writes residual program data. A closed app runs the result. Linking between them uses emit.shen and stages.shen in new processes. These binaries have fixed input fixtures for the two compile steps. The generator function itself accepts arbitrary well-formed interpreters in this core.

The third projection emitted 1,709 definitions with 178 generalizations and 156 folds. The gate compiler has 270 definitions. The small examples check for an actual recursive edge back to the same generalized key because they reach the path frontier before recording a separate fold event.

### Read the algorithm

* n.control schedules pending configurations. A key consists of the callee and its argument patterns. The worklist carries ancestor keys, and finished definitions deduplicate equal keys.
* n.drive resolves symbolic variables, evaluates known primitives, chooses static branches, and drives both sides of an unknown test. A residual edge preserves left-to-right call-by-value arguments. Only known literals are dropped.
* n.general first looks for an ancestor that accepts the new values. That yields a fold. Otherwise the whistle tests argument-wise embedding, with diving and coupling on concrete pairs, growth in signed magnitude for same-sign integers, and conservative widening for partial shapes. An embedding triggers forward generalization. The existing prefix stays intact.
* n.shapes keeps equal subtrees and introduces holes where values disagree. Distinct holes are independent, with no relational equality tracking across slots. A view keeps the whole runtime argument while exposing known projections. In out/shape.kl the head remains 7 and the tail stays dynamic. out/shape.trace shows the corresponding pair pattern.
* When a path has as many ancestors as the source has definitions, calls made while driving that row target all-dynamic keys. Other paths keep their own histories. Finite expansion can still require exponential space.

### Write your own interpreter

From nova with Shen/JIT installed, try this unannotated program. It consumes a list of multipliers and one dynamic input. The generator produces a compiler and the compiler specializes the list [2 3]. Running the result on 7 gives 42.

```sh
"${JIT_ROOT:-.tools/shen-jit}/build/shen-jit" eval \
  -l syntax.shen -l emit.shen -l out/generator.shen \
  -e '(let I (n.source [[main [ops x] [if [= ops [q []]] x [call main [tl ops] [* x [hd ops]]]]]]) A (n.link (nova.gen I) sample.cc "out/sample-cc") B (n.link (sample.cc [2 3]) sample.run "out/sample") (sample.run 7))'
```

A definition is [name [parameters ...] expression]. Variables are bare lowercase symbols. Use [q value] for literals, [call name args ...] for named calls, [if test then else] for conditionals, and hd, tl, cons, cons?, number?, =, <, +, -, *, simple-error for primitives. The q constructor just quotes data. It does not mark a binding time. See syntax.shen for shorthand. Use trusted source and simple printable literals. The supported numeric domain is fixnums. Unary lambda, apply, let, perform and then are supported. Arbitrary Shen macros and mutable global state are outside the core. No HOL4 or ISA-level correctness theorem is claimed. Loading a compiler or residual file executes code. Never load untrusted artifacts.

## Measurements

The packaged clean build passed 3,237 Shen assertions including 3,215 original checks, including direct projection comparisons, pair growth, mutual recursion, strict errors and a 50,000-element stack result. properties.py independently exercised all three CLI apps with 250 Hegel-generated cases plus boundaries and invalid files. Python only orchestrates those tests.

Both benchmark paths use Shen/JIT. bench.shen compares direct KLambda lowering of each interpreter with its generated residual over seven paired CPU-time runs in alternating order. Each pricing run computes five million quotes. Each gate run scans 20 million rows by repeatedly processing a 1,000-row sample. The checksums must match. The recorded median paired speedups were 1.89x for quote and 1.19x for gate. The gate data loop still does most of the original work. These microbenchmarks exclude compilation, process startup and I/O. Raw samples are in out/bench.log.
