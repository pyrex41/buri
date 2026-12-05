# Búri: overview

This is the long-form description that used to be the README (moved here on 2026-11-12 so the README can stay short). Current status is in [STATUS.md](STATUS.md); the next workflow is in [../TODO.md](../TODO.md).

## Why now

Anthropic's research post [Formal verification](https://www.anthropic.com/research/formal-verification)
describes using Claude to write proofs about the compiled binaries of real open-source libraries, checked
by the [Rocq](https://rocq-prover.org) proof assistant. Proofs like these used to need a lot of
specialist time, so they were rare for real code. If they can now be written for existing code, it should
be possible to verify a whole programming language implementation, not only individual libraries.

Búri applies that idea to Shen. AI agents write the proofs, Rocq checks every one, and a second independent
checker (`coqchk` or `rocqchk`) replays them. Nothing counts because an AI says it is correct.

## What it aims for

The goal is a checked theorem that says: for every Shen program, running it on a specific, pinned
implementation produces exactly the behavior Shen's semantics allows, or stops with a named resource error
such as running out of memory.

That claim has to hold for the actual bytes that run, not for a simplified model of them. The
[end-to-end plan](END-TO-END-PLAN.md) works towards it in three stages:

1. **Language and port:** Shen through a host language such as Scheme or Common Lisp, under stated
   assumptions about that host.
2. **Hosted process:** the exact executable, including its runtime and garbage collector, under a formal
   model of the operating system.
3. **Closed deployment:** everything the program depends on, down to a declared hardware interface.

Some things can never be proved, and stay as stated trust assumptions even at the end: the logic and proof
checker themselves, whether the specification says what people meant, the model of the processor, and
whether the physical chip matches that model.

Búri also supplies the language-level guarantees that [Vör](https://github.com/pyrex41/vor) needs, since a
proof that a business program meets its contract is only as good as the language it runs on.

### Bugs found upstream

Writing precise semantics turns up real bugs. Nine issues have been filed so far, and upstream has closed
eight as fixed. Búri's pinned sources may predate those fixes.

| Project | Fixed | Open |
|---|---|---|
| Shen-Scheme | [#46](https://github.com/tizoc/shen-scheme/issues/46), [#47](https://github.com/tizoc/shen-scheme/issues/47), [#48](https://github.com/tizoc/shen-scheme/issues/48) | None |
| Shen-CL | [#68](https://github.com/Shen-Language/shen-cl/issues/68), [#69](https://github.com/Shen-Language/shen-cl/issues/69) | [#70](https://github.com/Shen-Language/shen-cl/issues/70) |
| `shen-sources` | [#118](https://github.com/Shen-Language/shen-sources/issues/118) | None |
| Shen/JIT | [#1](https://github.com/tizoc/shen-jit/issues/1), [#12](https://github.com/tizoc/shen-jit/issues/12) | None |

## How it works

- **A precise meaning for Shen.** Shen compiles to a small core language, KLambda. Búri defines what KLambda
  programs mean as an executable semantics in Rocq, with the executable checking and certificate code in
  Shen.
- **Compare against the real thing.** Each implementation's actual compiler output is captured and checked
  against that meaning, instead of trusting a hand-written description of the compiler.
- **Machine-checked proofs.** Rocq checks every proof, an independent checker replays it, and an audit
  lists exactly which assumptions each theorem uses. No new axioms are allowed.
- **Proofs that can fail.** Deliberately broken compilers, captures and models are checked on every run, and
  each must be rejected. A gate that never fails proves nothing.
- **Honest reporting.** Proofs, tests, sampled agreement, open obligations and assumptions are kept
  apart in every report, and nothing is called verified without acceptance evidence.

## The tracks in more detail

The [complete end-to-end plan](END-TO-END-PLAN.md) specifies 41 work packages, from Shen semantics
through each host runtime, exact machine code and deployment software, with dependencies and acceptance
criteria in the [planning ledger](../spec/end-to-end-plan.json). These are planned obligations, not
completed proofs.

The [Scheme track](SCHEME-PORT.md) proves preservation for arbitrary admitted binding tails through an
actual captured compiler pass. The [Common Lisp track](CL-PORT.md) starts with source-bound strict
boolean admission and a restricted semantics proof. The [Shen/JIT track](SHEN-JIT.md) has a Rocq model
of its bytecode and the results of six feasibility spikes. The [ARM foundation](ARM-FOUNDATION.md)
has first theorems against the Sail model of Arm's
architecture specification. [Coalton](COALTON-ASSESSMENT.md) is assessed
separately as optional typed tooling.

## What works now

- **Independent Rocq proofs:** generic arithmetic compiler preservation for
  every expression, continuation, and initial stack; no compiled stack faults;
  relational evaluation adequacy/determinism; equational certificate-checker
  soundness conditional on valid rules; lexical evaluator fuel monotonicity
  and determinism; and `let`-to-lambda observational equivalence.
- **Shen proof certificates:** an explicit structural-induction proof of the
  same arithmetic compiler theorem, replayed by a small sorted equational
  kernel. Search/normalization is outside its acceptance path.
- **Equation bridge:** all 18 executable arithmetic equations and both compiler
  theorem statements are exported from Shen and checked against Rocq definitions.
  The exporter/source correspondence remains an explicit trust assumption.
- **Executable KLambda reference fragment:** lexical closures, partial and
  higher-order application, closed recursive definitions, conditionals, exact
  integer operations, pairs, explicit exceptions, and freeze/thaw. Unknown
  resource exhaustion is distinct from a language error.
- **Actual compiler-output validation:** 12 source/output schemas are captured
  from Shen-Scheme's real compiler and proved equivalent by Rocq for every exact
  integer input. A new required raw-data path performs decoding and lexical
  resolution inside Rocq, with round-trip, exact-input, normalization, and full
  record-coverage proofs. Capture provenance and the lower runtime remain trusted.
  See [the capture boundary](CAPTURE.md).
- **Source-linked encoder proof:** the exact loaded Shen file matches a formal
  program with universal termination, unique-output, and decoding round-trip
  proofs. Reader/compiler preservation, primitives, and native execution remain
  explicit obligations. See [the encoder boundary](ENCODER.md).
- **Registered KLambda validation:** all three actual encoder definitions are
  captured from the loaded image and checked against that proved program. A
  generic theorem preserves named bindings, shadowing, and recursive calls.
  See [the front-end boundary](FRONTEND.md).
- **Real Shen-Scheme comparisons:** 108 native cases, including evaluation
  order, lexical capture, lazy branches, currying, exceptions, large integers,
  and freeze/thaw. These are tests, not a preservation proof.
- **Adversarial gates:** Shen checks, Rocq regression examples, orchestration
  checks, and compiler, capture, encoder, and capsule mutations rejected by Rocq.
  Claim reports keep proofs, ground replay, tests, open obligations, and
  assumptions distinct.

Read [STATUS](STATUS.md) and [TRUST](TRUST.md) before interpreting any
result. A theorem about the arithmetic reference compiler does not verify the
Shen-Scheme compiler. A proved Rocq checker is not yet a proof of the Shen
checker's implementation.

## Run

The proof gate is an installed Rocq 9.3.0. `scripts/bootstrap-rocq` checks that
version and does not download a prover. Replay is `rocqchk`. On Linux x86_64
and macOS arm64, `scripts/bootstrap` installs the pinned Shen-Scheme v0.52
archive. On Linux aarch64 it installs the same linux-x64 archive and
`scripts/shen` runs it under `qemu-x86_64`.

```sh
make bootstrap
make check
make report
make demo
```

Bootstrap verifies the pinned Shen SHA-256 downloads and installs them under
`.tools/`. It uses Shen-Scheme v0.52, Shen 43.1, and the exact PR #117
typechecker overlay. See [toolchain provenance](../toolchain.lock.json).

`make test` runs the Shen tests. `make prove` regenerates the equation bridge,
checks all proofs, audits theorem dependencies for custom axioms, independently
replays compiled proof objects with `rocqchk`, and rejects broken variants.
`make conformance` executes the Shen-Scheme comparison corpus.

`make check-shen-jit` runs the opt-in Shen/JIT lane: its Rocq 9 proofs and the comparison with the named
binary. It needs the Rocq 9 and `qemu-riscv64` container set up by `spikes/jit-in-model/setup.sh`, and the
binary built by `ports/shen-jit/build.sh`; its paths still assume that container.

`make report` reruns every gate and emits `_build/report.json`, exact source and
host hashes, theorem signatures, assumption inventories, and logs. This is an
unsigned evidence report, not a verified-port badge.

## The first compiler theorem

For every finite natural-number expression `e`, continuation `k`, and stack `s`:

```text
run(compile(e, k), s) = run(k, cons(eval(e), s))
```

The expression language has literals, addition, and multiplication. Naturals
are structural Peano values, so the theorem does not silently assume machine
integer overflow behavior. The arbitrary continuation includes code that can
fault: the theorem preserves its modeled outcome as well.

The [Shen certificate](../proofs/compiler.shen) contains every case and rewrite.
The [Rocq proof](../rocq/Arithmetic.v) is independently checked by an established
kernel. [The exact scope](SEMANTICS.md) explains why this is a useful initial
preservation proof and not a claim about arbitrary Shen programs.

## Project map

| Path | Role |
|---|---|
| `spec/arithmetic.shen` | Closed sorted signature and executable defining equations |
| `shen/kernel.shen` | Shen equality/instantiation/structural-induction checker |
| `shen/equations.shen` | Term validation and reference normalization |
| `shen/klambda.shen` | Broader inert KLambda-like reference interpreter |
| `rocq/` | Independent semantic definitions, proofs, and assumption audit |
| `shen/export-rocq.shen` | Checked-equation bridge generator; currently trusted correspondence |
| `rocq/Wire.v`, `Resolve.v`, `Normalize.v`, `NativeValidation.v` | Checked raw-data validation and lexical/arithmetic preservation |
| `shen/wire.shen`, `rocq/Encoder.v`, `EncoderSource.v` | Source-linked encoder program, semantics, and correctness proof |
| `rocq/EncoderNames.v`, `EncoderFrontend.v`, `EncoderKLambda.v` | Named execution preservation and validation of registered KLambda |
| `shen/export-wire.shen` | Raw capture of the real compiler input/output |
| `ports/shen-scheme.shen` | Native test adapter; intentionally executes trusted fixtures |
| `tests/` | Hostile proofs, reference regressions, native conformance |
| `PLAN.md` | Dependency-ordered route to actual port preservation |

## Why Rocq alongside Shen

Shen remains the executable domain and port interface. Rocq gives the foundational
proofs an independent checker. That avoids relying solely on the very port being
investigated. Lean would also be viable; this repository chooses one external
foundation to keep the correspondence obligations tractable. See the
[decision record](PROOF-FOUNDATION.md).

The [trust audit](TRUST-AUDIT.md) records the remaining obligations, proven
typed transport protocol, reachable byte domain, and concrete counterexamples
to unrestricted native halving and metadata/executable identity.

The [observed compilation lane](OBSERVED.md) now validates the three paired
KLambda/Scheme definitions captured during actual installation by a controlled
loader. It proves administrative binding preservation and canonical target
execution under the explicit primitive and runtime assumptions.

The [sealed encoder](SEALED.md) runs the checked target bodies with seven
private helper procedures and a restricted Chez import environment. Its exact
capture is checked for lexical dependency closure and target linkage. It avoids
the legacy identity guard's rebinding race. Chez implementation refinement
remains an explicit obligation.

[Native execution proofs](NATIVE.md) now cover the captured constructor,
exact shim bodies and an instruction-level lexical machine under arbitrary
ambient rebinding. The remaining native boundary is explicit: Chez/library
implementation and representation contracts, not an assumed correct shim.

The exact sealed encoder now has universal codec refinement in Rocq: all finite
supported datums terminate in the instruction model with canonical bytes and
roundtrip decoding. The captured pure Shen tagging functions have execution
proofs too. Independent source parsing and exact compiler-record identity bind
the codec artifacts together. See [CODEC-CORRESPONDENCE](CODEC-CORRESPONDENCE.md)
for the admitted domains and remaining native provenance boundary.

[OBSERVER-PROVENANCE](OBSERVER-PROVENANCE.md) adds the boolean-aware bootstrap
body proof, captured installer effect-order and failure proofs, checked source
snapshot data-flow, and a generic preservation step for the pinned upstream
`merge-nested-lets` compiler pass. Native effect/IO contracts and the rest of the
Shen compiler remain explicit obligations. The native syntax decoder also fixes
Scheme `and` to preserve its final operand value.

[CHECKED-IO](CHECKED-IO.md) fixes a concrete observer assumption: Shen's
`write-to-file` can silently suppress text under `*hush*`. Controlled observers
now read each output back and reject mismatches. The captured wrapper's success
postcondition is proved against a truthful-read contract. Compiler preservation
also now covers arbitrary binding lists, including effects and shadowing, under
explicit syntax-admission premises.

[Implementation correctness ledger](CORRECTNESS.md) records the exact
numeric-wrapper, fresh-name, call-ordering, three-definition loader and read
adapter proofs, their domains, and the remaining path to full preservation.

[Six-stage progress](SIX-STAGES.md) now includes two-way pure instruction
refinement, general effect-preserving let insertion, changing-generator freshness,
all loader failure positions, and an executable private axiom-free congruence
kernel with checked raw admission and native rebinding regressions. The full
six-stage goal remains open; its scoped evidence ledger is machine checked.

## Evidence history (from the README, as it stood on 2026-11-12)

### The ledgers

As of commit `1495f49` (7 November 2026):

| Ledger | Status |
|---|---|
| [Work packages](../spec/end-to-end-plan.json) | 0 of 41 done: 18 in progress, 23 planned |
| [Six-stage plan](../spec/six-stages.json) | 0 of 6 done: all partial |
| [Obligations](../spec/obligations.json) | 208 total: 20 discharged, 49 partial, 98 open, 19 assumed, 11 refuted, 7 superseded, 4 foundation |
| [Semantics targets](../spec/release-charter.json) | 27 total: 7 partial, 20 planned |
| [Release pins](../spec/release-charter.json) | 20 total: 11 pinned, 2 identity-only, 7 unpinned |

### The last full check

`make report` passed (rc 0) on 12 November 2026 on the tree committed as `b314bc7` (tree
`5f2f9c7220f38d37ebb8ef31edfc95470ddec0de`, branch `p2/r21-base-land`: the Shen/JIT 0.6 lane with the Coq 8.18
fix to `rocq/JitEqBudgetStep.v` merged), in an emulated Linux x86-64 container (`--platform linux/amd64` under
Docker Desktop on an aarch64 host) with the bundled Coq 8.18.0. Log sha256 `09d47b1b...`, `_build/report.json`
sha256 `6cdef54c...`; the full record, with every hash, is in [docs/STATUS.md](STATUS.md) under
r21-base-land. `make prove` under Coq 8.18 exited 0 inside it (as part of `make check`, not run standalone).
The Shen/JIT audit module has 710 statements, all closed, and the proof-mutation pin is 268 (117 of them
Shen/JIT mutants); the measured count equals the pin. The previous `make report` pass was on 7 November 2026
at `1495f49`, before the 0.6 re-pin. Later commits that change only docs or the ledger keep these results;
for any other tree they are UNKNOWN until `make report` is rerun.
Since then p2/int merged r22-emit-check's JitEmitCheck (merge branch `p2/r21-emit-check-land`): on that tree the
Shen/JIT audit module has 753 statements (710 plus 43) and the proof-mutation pin is 272 (268 plus the four
ShenJitEmitCheck mutants), so the audited total in `rocq/audit.d` is 1,714. Those were checked by the Shen/JIT lane
and by compiling each new mutant in Rocq 9.3; `make report` was not rerun on it, so its totals are UNKNOWN there
and the table below still states the `b314bc7` measurement.
p2/int then merged the front checkers (share, inline, copy/fold; merge branch `p2/r21-front-land`): on that tree
the Shen/JIT audit module has 864 statements (753 plus 111) and the proof-mutation pin is 294 (272 plus 22
ShenJitFront mutants; 143 Shen/JIT mutants), so the audited total in `rocq/audit.d` is 1,825. These are counted
from the merged tree, not measured by `make report`, which was not rerun: UNKNOWN until it is.
p2/int then merged r22-emit-sim's JitEmitSim (merge branch `p2/r22-sim-land`, the refutations of
`preservation'_statement`, `call_preservation'_statement`, `call_preservation_src'_statement` and
`raise_resolve_statement`): on that tree the Shen/JIT audit module has 879 statements (864 plus 15) and the
proof-mutation pin is 300 (294 plus 6 ShenJitEmitSim mutants; 149 Shen/JIT mutants), so the audited total in
`rocq/audit.d` is 1,840. These are counted from the merged tree, not measured by `make report`, which was not
rerun: UNKNOWN until it is.
On branch `p2/r22-front-cutderef` (cut-fail rule and deref= counterexample, `rocq/JitFrontProlog.v`) the Shen/JIT
audit module has 871 statements (864 plus 7) and the proof-mutation pin is 298 (294 plus 4 ShenJitFrontPrologCut
mutants), so the audited total in `rocq/audit.d` is 1,832; counted, not measured by `make report` (not rerun: UNKNOWN).
p2/int then merged r22-front-cutderef (merge of `p2/r22-front-cutderef` `54bef61` onto the r22-sim-land tree): the
Shen/JIT audit module has 886 statements (879 plus 7) and the proof-mutation pin is 304 (300 plus 4 ShenJitFrontPrologCut
mutants; 153 Shen/JIT mutants), so the audited total in `rocq/audit.d` is 1,847; counted from the merged tree, not
measured by `make report` (not rerun: UNKNOWN).

On 2026-11-12 the main session merged `p2/r21-sms-fresh-fix` into `p2/int` (the `Fresh m` repair Reuben approved, item 10): the Shen/JIT audit module is 915 statements and the pin 306, by arithmetic until the lane and `make report` re-run.
Reports are unsigned. The GitHub Actions workflow installs Rocq 9.3.0 and runs `make report` with a
360-minute limit. That job has not been measured here (UNKNOWN). For evidence, run `make report` on the
installed Rocq 9.3.

| Gate | Result |
|---|---|
| Rocq audit | 1,671 audited theorems, replayed with `coqchk` |
| Proof mutations | 268 deliberately broken variants, all rejected |
| Shen test suites | 1,126 checks across 27 suites |
| Shen-Scheme comparisons | 108 cases (tests, not proof) |
| Orchestration checks | 27 |

