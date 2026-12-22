# Current evidence boundary

This status describes the committed source, not a prediction of future work.
Use `make report` for historical evidence and `make atlas-prove` for Atlas.

## Atlas program generation

[Atlas](ATLAS.md) emits Shen and KLambda from a binary interpreter and
static data. The affine instance has a HOL4 proof for every mathematical
integer input under Búri's KLambda model. The recursive expression interpreter and its five emitted functions
also have an all-integer HOL4 equality proof under a 600-step model.
A further three-function square instance passed the candidate proof.
HOL4 also proves the affine template for arbitrary integer coefficients
and inputs conditional on source shape, certified rows and output validation.
The 3,2 files witness the conditions. The ANVIL trace proves argument
structure only. The row validator compares decoded KLambda definitions with reconstructed
IR bodies. K14 reconstructs the flat-pattern derivation from core and
tape and rejects four mutations that pass the envelope check.
Archive HOL4 independently proves verified_tree and verified_affine over
exact source, core, IR and proof bytes. These establish allocationWF,
online generation and, with unlimited stack, modeled acceptance and equal
observations for all dynamic inputs. The accepted_tree
and accepted_affine theorems also prove modeled checker execution
with the supplied tape for all sufficiently large fuel budgets.
The shared hashes do not prove agreement of the two formal decoders.
The checker source proof covers ten fixed
definitions. All five source links replayed. Under an unlimited stack
and allocationWF, AtlasChecked.online_correct proves modeled checker
acceptance and observational preservation for each specOnline output.
AtlasBundle.candidate_bundle binds the seven candidate files and proves
source, unchanged decoded core and KLambda agreement with exact
residual parameter projection for the expression
and helper fixtures. The helper fixture passed K14 replay with a three-argument function.
AtlasSound.serialized_sound proves equal Atlas observations for every
dynamic input given exact modeled checker success, allocationWF, matching
decoded files, the last-row root guard and an unlimited stack. It does
not assume online generation. Both fixtures pass the guard. K14 still
requires a separate semantic premise for the emitted definitions.
General emission, host execution and native refinement remain
open. These results close no production RV64GC obligations.

On 22 December 2026 both [Atlas jobs](https://github.com/pyrex41/buri/actions/runs/50982464739)
passed at `1593619`. All 48 entries in the K14 replay manifest verified.
All ten shared input hashes matched. The archive job rebuilt
HOL4 and checked all 32 v18 targets and both v17 refutations. See the
[theorem list](../migration/atlas-v18.audit) and [downloaded artifact
hashes](../migration/atlas-ci.json). These jobs do not qualify the
separate repository-wide workflow.

The historical Linux replay at `cb847da` passed `coqchk` with 1,876
audited theorems, 18 equation bridges and 12 native compiler schemas.
The historical sources and replay scripts were unchanged through
`1593619`. Local macOS replay stopped at the stack-limit request.

## Shen-JIT v0.21 on RV64GC

The allocator-size packet has 14 independently reviewed HOL4 statements.
Focused replay checks twelve. Starting from the same wrapper entry at
0x4e1ee, the non-null path reaches its branch destination in 17 steps.
The null path delegates to malloc and reaches its branch destination in
18 steps. Both proofs track stack stores and the received request through
the unsigned comparison. The unsigned threshold is 2^63 − 4097, and
a mathematical request of 2^64 encodes as zero in the received word.
Both paths have nonhalted entry witnesses at threshold equality with
the locked code bytes, a mapped stack and a separate errno slot. The
non-null pointer is synthetic and carries no ownership guarantee.

Supporting HOL4 lemmas derive both five-step calls to the errno helper
from the full code premise. Each returns the address in x4 minus 164.
The four-byte stores of 12 preserve executable bytes under the specified
separation conditions. From 0x4d676 and 0x4e560, respectively, the malloc
and realloc epilogues take nine and eleven instructions to restore the
stack pointer and return to the saved link with bit zero cleared. These
conditional results require aligned reads of the specified stack values.
Separate readback lemmas show that the errno write leaves all nine
realloc saves and all seven malloc saves readable. Prefix lemmas expose
14 and 11 successive PCs respectively. Given the corresponding post-write
memory, epilogue entry registers and full code, HOL4 derives the restored
caller registers, zero result and exact return PC for both paths.

Under the full code and failure preconditions, requests at or above the
threshold first return null after 38 instructions for existing backing
and 35 for null backing. The null case also requires malloc stack safety.
The proofs track every intermediate PC, restored registers and final
memory. These imply strict received-word bounds for successful returns
and the two corresponding request bounds under the bridge premises.
For requests below the threshold, HOL4 preserves the full code after
the stack saves and excludes a return through the comparison destination.
A successful first-return trace from that state lifts to a wrapper trace
with 17 or 18 additional instructions, respectively, provided the wrapper
starts nonhalted.

From 0x4e232, a 16-byte-aligned pointer and a zero byte at pointer
minus four select the short offset path. Six instructions reach 0x4e260
with the two-byte offset and the slot byte loaded from machine memory.
The [eight-step theorem](../hol4/allocator/vm-root-allocator-size/HeaderReads.sml)
`realloc_short_header_address` then shifts the unsigned halfword by four
and subtracts it from register 10. Register 13 holds that address at
0x4e268. The proof derives the shift bound from the halfword load and
preserves the intermediate PCs and host frame under the same code and
bare-state premises. A direct HOL4 build and reload checked this lemma.
A fresh `make hol-size-candidates` replay also saved both header theorems
and matched the 12 reviewed candidate results on 21 December 2026.
This conditional result does not establish object validity or ownership.
Both successful allocation trace witnesses remain open. These implications
alone do not establish that allocation succeeds. The size packet is
separate from the 304 registered L3 targets.

Focused HOL4 replay checks all eight [allocator guard statements](shen-jit/scoped-proofs.md)
and all four growth statements, plus all four malloc statements. With installed instruction bytes, the
specified bare state, nonnull input and a separated aligned stack, 14
steps save nine registers and reach the unsigned comparison at 0x4e212.
For the full positive-capacity growth case, 27 steps from 0x110e2 reach
0x4e232 or 0x4e216 according to the request. The accepted branch implies
the resource invariant for a prospective push. The proof does not execute
that push or establish allocation success. These packet results are
separate from the registered L3 inventory.

The malloc proof starts at 0x4d64e with the installed prefix, a bare
state and an eight-byte-aligned stack pointer of at least 64 whose
frame misses the instruction bytes. After 11 steps the stack pointer
has decreased by 64, seven registers have been saved, and x11 contains
2^63 − 4097. Two nonhalted witnesses take the next unsigned branch
to 0x4d688 for a request of 512 and to 0x4d668 for equality. These
local witnesses do not establish reachability from a Shen program.

HOL4 proves [conditional execution of both captured arithmetic blocks](../migration/ISA.md#arithmetic-paths).
With a matching two-argument frame in the masked bare RV64 model, every
64-bit operand pair takes 7 steps to the tag-miss exit, 14 steps to the
overflow exit, or 18 steps to the masked return address with the exact
signed tagged result. Each operation, input pair and return word has a
non-halted model witness. Production installation, virtual memory, caller
and handler execution remain open.

Run `make hol-l3-021` to replay five installed-byte and 304 L3 targets.
The 16 allocator statements above are included in that count. They cover
conditional execution and witnesses. Allocator return remains open.
Five L3 results cover decoding at all 38 sites in the installed arithmetic blocks,
scheduling the arity branch, and one full L3 step at either jump site.
Both step results require a zero host mailbox. HOL4 derives the fetch
and final PC 0x661c2 under bare translation and memory agreement, with
a witness for each block. The other result assumes matching fetch and
the expected post-fetch PC. Production virtual memory,
installation and execution of the handler remain open.

With the six modeled interrupt sources masked and no pending transfer,
the [arity guard](../migration/ISA.md#arity-guard-from-entry) starts at
either installed function entry in bare RV64 with zero mailbox and memory
agreement. For every input register assignment, two L3 steps select the
arithmetic body when x12 is 2 or the jump otherwise. A third step reaches
0x661c2 for every wrong count. HOL4 proves that each input has a witness.

Sixteen [body simulations](../migration/ISA.md#body-simulation) connect
each successful Búri step after the guard to a full L3 step, with the
same bare-state and interrupt assumptions. They cover both operations.
A rejected Búri read does not imply a fault in L3.

The [frame counterexample](../migration/ISA.md#frame-counterexample) proves
that the current entry contract does not guarantee a readable first-argument
slot for the continuation. This leaves the prefix proofs intact.

The [composed reload theorem](../migration/ISA.md#slow-operand-reloads)
requires the original x18 at x8 + 16 and the next six installed bytes.
Under those additional premises, the tag miss and overflow paths reach
offset 68 in 9 and 16 steps respectively, with the original operands in
x10 and x6. With the following twelve bytes installed, the
[retagging theorem](../migration/ISA.md#slow-dispatch) reaches offset 80
on a tag miss after 12 total steps or offset 216 on tagged overflow
after 19. The [four publication stores](../migration/ISA.md#publication-stores)
and [seven other instructions](../migration/ISA.md#publication-registers-and-transfer)
from offset 216 through 250 have individual step proofs. The [30-step overflow theorem](../migration/ISA.md#composed-overflow-transfer)
reaches 0x66196 from either arithmetic entry under the additional alignment,
slot, installation and separation premises. With the stub installed
and protected from the five writes, the [33-step call theorem](../migration/ISA.md#overflow-call-to-sj_primitive)
reaches the locked ELF address of `sj_primitive` at 0x1da40. A [separate return theorem](../migration/ISA.md#conditional-helper-return)
starts at the helper epilogue, 0x1da72. Under explicit post-call
premises it reaches 0x66182 for a cleared result or entry + 254 for
an ordinary result. With additional frame and code premises, the
[ordinary return](../migration/ISA.md#ordinary-caller-return) reaches the
masked caller address in 15 steps from 0x1da72. The [stack proofs](../migration/ISA.md#helper-stack)
preserve x2 up to helper entry and separately establish the first three
instructions there. The [helper prologue](../migration/ISA.md#primitive-prologue)
reaches 0x1da80 for every selector given its own entry premises.
The [49-step theorem](../migration/ISA.md#overflow-to-the-runtime-body)
connects the tagged overflow path through that prologue for both blocks.
It assumes initial installation, alignment and separation, and preserves
the 8,190-byte function image. The five VM readbacks hold at that point.
[Local runtime results](../migration/ISA.md#runtime-frame-and-selector)
cover frame setup and the selector branch, including the signed table
load for in-range selectors. The [69-step composition](../migration/ISA.md#arithmetic-handler-entry)
reaches 0x1dc34 on tagged overflow with the original operands in x12 and x21.
The [first eight handler instructions](../migration/ISA.md#integer-path) reach
0x1f146. The [runtime range check](../migration/ISA.md#runtime-range-check)
reaches 0x1f752 on both tagged overflow paths. The [error call](../migration/ISA.md#error-argument-boundary)
reaches raise_with at 0x1c500 with the integer overflow message. The [exception handler proofs](../migration/ISA.md#exception-frame-and-root-call)
cover the ten-step prologue, one-step empty and eight-step nonempty handler
branches, and four-step call to vm_root. For an empty handler stack the
15-step composition reaches vm_root entry under explicit layout assumptions.
The [installation theorem](../migration/ISA.md#handler-installation) connects
the three local code predicates to the 278 locked bytes. Under the joint image,
table and memory premises, subtraction overflow reaches vm_root after 112
steps and addition overflow after 113. The machine memory at the address
in x11 holds 26. Root registration, loading and unwinding remain open.
The [local vm_root proofs](../migration/ISA.md#local-root-instructions)
cover the local code predicates for the installed 148-byte image, including
the frame, VM reads, capacity decision, null checks, realloc call and register
restoration. HOL4 also checks a twelve-step prefix and a separate five-step
publication sequence under explicit layout assumptions. The resource-loop
packet proves finite iteration and arithmetic non-wrap results only under its
safe-input and transition premises. Caller full-capacity arithmetic is local
conditional under explicit natural-number premises; caller reachability,
allocation bounds, shared overflow-path handoff, saved-root slot lifetime and
whole-call composition remain open as separate gates.
Under the installed-code and register premises at 0x110e2, HOL4 checks
both paths to allocator entry at 0x4e1ee. Starting with zero capacity takes
eight steps and requests 512 bytes. Positive full capacity c below 2^60
takes ten steps and requests 16c bytes. Both paths preserve the pointer
in x10 and memory. The [allocator wrapper](../migration/ISA.md#allocator-provenance-and-return-paths)
takes two instructions from its own installed entry to 0x4e1f6,
preserving the return link, argument registers and memory. No theorem yet
connects the allocator body to a return.

Starting separately at the return PC 0x110fc, a non-null result takes
five steps to publication after reloading count and storing capacity.
A null result takes ten steps to the diagnostic call under the specified
stream reads. Each continuation has a nonhalted entry witness. Printing
and termination remain open.

A zeroed VM prefix covering offsets 312–335 gives zero values for the
root pointer, count and capacity. Execution of the initialization code
remains open.

Eight [root-stack arithmetic results](../migration/ISA.md#from-a-full-root-array-to-the-allocator)
cover pushes, bounded pops, callback restoration and the size boundary.
The doubling proof assumes a request below 2^63 bytes. The restoration
proof assumes capacity has not decreased. Neither condition has been
established for every production execution.

Seven additional HOL4 results relate the mathematical request to the RV64
word. With capacity below 2^60 and a full, positive-capacity array satisfying
the resource invariant, a request word below 2^63 − 4097 suffices to preserve
the invariant after doubling and pushing. The zero-capacity case uses 512
bytes for 64 slots. At capacity 2^60 the mathematical request wraps to zero
in a 64-bit word, so the word comparison alone cannot establish the bound.
This arithmetic witness says nothing about reachability. The nonnull growth packet now connects the comparison to execution under
its entry premises. Allocation success and return remain open.

The [next proof packets](../migration/l3-queue.json) track the required calling
convention, runtime and virtual-memory work.

[Dispatch replay](shen-jit/dispatch.md) checks 81 adjacent transitions
and five jump transitions using fixed instruction and data tables
reconstructed from the trace. Two expanded QEMU runs observed the five
destinations with matching projected registers in the next filtered events.
Two separate QEMU debugger runs matched 91 instruction samples and 16
load reads. HOL4 checked the sampled addresses and values. Memory safety,
hardware retirement and runtime invariants remain open. HOL4 replay proves all
42 registered v0.21 model statements. Five cover execution
from two captured arithmetic entry points, including register representation,
arity mismatch and conditional add and subtract behavior. The fifth asks
for witnesses for seven cases per operation. Synthetic frame checks leave
runtime reachability open. Nineteen [runtime obligations](shen-jit/dispatch.md#runtime-models)
cover representation, allocation, roots, copy routing and object construction.
The models take collector outcomes as inputs. No universal production
execution theorem has been established.

The historical lowering checker, primitive and continuation modules
contribute 45 statements. The seven JitEmitRule families contribute
42 further proof-valued definitions. Each family has three empty
inductives. Its map and all statements cannot establish that any real
instructions implement an expression. The HOL4 proofs remain UNKNOWN.

The declaration queue supplements the five Combined Scheme names absent
from the historical glob captures using their source spans and ordered
members. JitLowerKont, JitEmitKont and ContractLogic are partial. Their 14 newly
identified induction obligations remain untyped. A HOL4 induction rule
over indices alone would drop the Rocq motive's derivation argument.
An exact translation needs an explicit derivation representation or a
checked correspondence that justifies erasure.

The 84 JitLowerStep statements include simulation and the strict decrease
of the source measure on stuttering steps. The measure and the normalization
model's folded-constant count use natural numbers. The JitNormStage0 and
JitEmitKont statements add six more typed obligations. These are historical
models. Their statements, even when checked against the old object files,
do not assert that a v0.21 executable refines Shen.

Run `make jit-queue` for the historical JIT dependencies. Keep other port
packages in the repository-wide inventory for migration parity. Chez is
absent from the 64-object JIT snapshot. Use `python3 scripts/proof-package.py list --jit`
to select bounded assignments from this graph.

`make hol-jit-bytecode` elaborates the historical 0.6 register machine
through its loader, primitive dispatch, call transitions and execution loop.
The five registered statements concern the symbol codec. Their proofs and
the correspondence of the imported definitions remain UNKNOWN.

HOL4 replayed **42 of 42** registered v0.21 model obligations.
These include **all 23** from Búri commit `13ea332` with unchanged statement
hashes. Run `python3 scripts/model-coverage.py` to compare the recorded
conclusions with the original set and check replay input hashes.
Both counts describe the local model. Production implementation correctness
remains UNKNOWN.
The [replay manifest](../migration/production-replay.json) records the
original term hashes, proof inputs and empty pending set. The count
includes the existential ordinary-call witness and a universally quantified
path-coverage statement with existential frames. It is not a count of
universal compiler correctness theorems.

`make hol-jit-entry021 SHEN_JIT_REPO=../shen-jit` checks the pinned release
blobs and rebuilds the [proof wave](shen-jit/scoped-proofs.md). The function
proofs cover add and subtract on fixed captured code with the stated frame
premises. The five [allocation failure controls](../hol4/buriJitSweep021Script.sml)
use a supplied retirement list. Actual GC reachability, compiler coverage,
C correspondence and whole-system execution remain UNKNOWN.

Five further [byte-model theorems](shen-jit/dispatch.md#conditional-execution-from-installed-bytes)
use the captured add and subtract bytes in a unified byte memory. Run
`make hol-installed021` to replay them. The original premise fixes 58 executable bytes
per operation. The full 62-byte premise also covers the wrong-count jump
to 0x661c2. Two matching QEMU runs observed that address in the JIT
arity field. The RV64 executable uses the arena, scalar and TLS build
overlays. The [source comparison](../migration/rv64-overlay.json) covers
the seven affected build inputs. Execution of the handler remains open. Emission,
actual installation and architectural refinement remain open.

The original guard checks
include seven ground HOL4 comparisons. At slot 2, a closure
with arity 2 and no alternate entry jumps to label 7 in the constructed
historical state. The v0.21 guard model falls through for count 2.
The emitter compares the full packed arity word and then its high half.
It also recognizes a matching foreign function header. See
`src/runtime/jit.c` lines 4489–4509 and `src/runtime/loader.c` lines 393–401
at the revision in [the entry manifest](../migration/entry-v021.json).

The model assumes successful loads. It does not establish a reachable
heap, executable instruction semantics, or a refinement from C to RV64.
Treat the different branch decisions as a version difference. A proof of
production behavior still needs a v0.21 transition relation and a connection
to the actual emitted bytes. Sealed binding, redefinition and inline
invalidation also need separate correspondence checks.

`make check-jit-entry-rv64` runs the pinned ELF with the release libraries
under qemu-riscv64. Set RV64_RUNNER to a wrapper executable if needed, or
an empty string on native RV64. On the pinned ELF, QEMU returned 41 for
the ordinary binary function and 73 for the unary and non-procedure
controls. The dynamic caller returned 9 before redefinition and 5 after.
These observations cover explicit program inputs. They do not identify
which generated instructions ran or prove dynamic call correctness.

## Evidence by claim

| Claim | Evidence now | Important limit |
|---|---|---|
| Arithmetic compiler continuation preservation | Generic Rocq theorem and Shen induction certificate | Small reference compiler, not a Shen port |
| Compiled arithmetic cannot underflow at Halt | Rocq corollary for all expressions/stacks | No OS memory/stack/resource claim |
| Arithmetic relational semantics agrees with evaluator | Rocq soundness, completeness, determinism | Formal model only |
| Equational certificate checking preserves valid equations | Rocq theorem conditional on the supplied rules being valid | Not yet an implementation proof for `shen/kernel.shen` |
| Lexical evaluator results survive increased fuel | Rocq universal fuel monotonicity theorem | Narrow formal fragment; no termination theorem for arbitrary programs |
| Lexical terminating outcomes are unique | Rocq theorem across all fuel witnesses | Divergence and liveness remain separate |
| Let lowering to lambda application preserves outcomes | Rocq equivalence theorem | Formal pure lexical fragment |
| Shen arithmetic equations match Rocq equations | 18 generated universally quantified equality lemmas | Exporter and source correspondence are trusted |
| Exported compiler goals match proved goals | Two generated Rocq theorem applications | No proof of certificate serialization/exporter implementation |
| Actual Shen-Scheme compiler output preserves 12 arithmetic schemas | Raw-data validation in Rocq, with name-resolution and normalization preservation for every integer environment | Capture provenance and Scheme primitive/runtime semantics remain trusted; not universal compiler correctness |
| Canonical captured-data transport | Generic codec round-trip, exact decoding, and injectivity proofs | Native primitive and execution correspondence remains open |
| Exact Shen encoder source matches a correct program | Source equality plus generic termination, unique-output, and decoder round-trip proofs | Admitted first-order semantics; native reader/compiler, primitive, and representation preservation remain open |
| Registered KLambda for all three encoder functions preserves the proved program | Complete capture validation plus generic named-execution preservation, including recursion and shadowing | Source metadata/capture provenance and tagging, primitive contracts, and backend/runtime remain trusted; not a full compiler proof |
| Typed tagging protocol recovers the exact syntax tree | Generic Rocq roundtrip, injectivity, wire composition and exact-root validation | Captured pure tagging targets now proved; host execution, bootstrap tagging and IO remain trusted |
| Byte recursion stays in its finite character domain | Generic call-bound theorem plus exhaustive native checks of 256 codes × 9 counts | Unrestricted native halving has a concrete counterexample; sealed target now universally refined in the model; stock native counterexample remains |
| Every supplied capture record is checked in order | Generic record-coverage theorem and an exact 12-record release check | Cannot establish the provenance of the supplied data |
| Native Shen-Scheme agrees on selected cases | 105 actual execution comparisons | Sampled evidence only |
| Kernel/evaluator reject regressions and malformed evidence | 45 kernel, 36 evaluator, and 16 encoder and 8 capture-adapter checks | Tests do not establish checker soundness |
| Wrong compiler instructions and false equations rejected | Fifty-seven Rocq mutation cases, including eight altered native constructors | Tests of the gates, not a completeness claim |
| Full Shen-Scheme or any other port correct | OPEN | No verified-port claim |

The audit enumerates 347 theorems/corollaries/bridge goals and prints their exact
signatures and assumptions. It requires no custom axioms and independently
rechecks their compiled proof objects. The rule-validity premise of
`check_sound_under_rules` is an explicit theorem hypothesis, not a discharged
claim about arbitrary imported equations.

`buri.obligations` is a static inventory. `proof-available` means an artifact
exists; it is not acceptance of the current checkout. Only a fresh successful
gate run produces `_build/report.json`. Reports are unsigned and retain exact
source hashes, toolchain identity, theorem log, and remaining assumptions.

The native validation lane has 78 additional Rocq regression examples and eighteen
orchestration checks. The raw input string, decoded records, names, and arithmetic
normalization are covered by the new formal path described in [CAPTURE](CAPTURE.md).
[ENCODER](ENCODER.md) describes the source-linked program proof. The broader Shen
evaluator, Shen proof checker, and native execution of the encoder still require
implementation-correspondence proofs.

[FRONTEND](FRONTEND.md) specifies the registered-KLambda validation boundary.

[TRUST-AUDIT](TRUST-AUDIT.md) records every remaining trust obligation, the
large-integer halving and mutable-metadata counterexamples, and 260 native trust
regressions. The tagged protocol is proved; its Shen implementation is not.

[OBSERVED](OBSERVED.md) describes the new controlled load path: actual frontend
KLambda and actual backend Scheme are captured as the Scheme is installed.
All three pairs are validated, with generic administrative-let preservation and
proved successful source-to-target execution, encoder termination and unique
output in the admitted semantics. The observer, reader, primitives and Chez
remain trusted. This adds 12 native observer checks; it does not certify the
stock loader or a binary, or enforce immutable runtime bindings.

[BINDINGS](BINDINGS.md) documents the single-read source snapshot, explicit
runtime dependency inventory, and live procedure-identity guard. Eight native
checks exercise actual helper rebinding and fail-closed execution. Three new
abstract version-vector theorems are independently checked; native guard
refinement, full transitive closure and concurrent rebinding protection remain
open.

[SEALED](SEALED.md) adds a separate immutable execution lane: three checked target
bodies plus seven private helper lambdas, with complete syntactic dependency
coverage up to 27 named Chez primitives. Eight additional audited proof goals
cover closure, exact target linkage, dependency-resolution noninterference and
the exact capture. There are 271 sealed native checks, including a synchronized
concurrent global-rebinding regression. This lane does not use the legacy
identity guard. Captured constructor/shim execution is now proved in the model
below; Chez/library implementation, primitive internals and concurrent input-data
mutation are not proved.

[NATIVE](NATIVE.md) replaces the remaining constructor/shim assumptions with
code-linked execution proofs in an explicit pure Scheme model. The new observer
captures all ten generated constructor definitions, with typed booleans. Twelve
proof goals check exact decoding, all constructor components, assembly for
arbitrary supplied target bodies, failure cases and the authority/entry shapes.
The exact seven helper bodies are interpreted and proved, including all-natural
exact halving and specified boolean errors. An instruction machine proves that
arbitrary ambient rebinding steps cannot change a completed private result;
this is instantiated on the exact decoded capsule. There are 55 new audited
goals, 12 additional semantic regression examples, 19 new native checks, and
eight new rejected constructor mutations.

The new exact-rational sealed division avoids the pinned host's inexact-halving
counterexample. Unused `eq?` and `inexact` imports are removed. The stock lane is
unchanged. Chez implementation refinement, the 27 primitive/representation
contracts, observer/compiler
provenance, and concurrent input-object mutation remain open. The legacy
identity guard is still unverified and is not used by the sealed lane.

## Evaluator-to-instruction refinement

`NativeSimulation.v` now proves, for every private program, environment and
expression, that a non-exhausted functional evaluation has a finite instruction
execution with exactly the same result. This includes returned values, exact
raised owner/message payloads and unsupported operations. Recursive calls,
left-to-right argument evaluation and short-circuiting are covered universally.
The instruction budget is existential; it is not the evaluator's nesting fuel.
Any completed instruction execution interleaved with ambient rebindings must
have that same result, including failures. This assumes the modeled separation
of private cells and ambient state.

`NativeApplications.v` transfers the actual captured constructor's arbitrary
three-target assembly and arbitrary-program authority-request proofs to the
machine, plus both specified malformed-input errors. Sixteen additional audited
goals cover this bridge and its applications. These are model refinement proofs,
not additional native test cases or a Chez correctness claim. Both engines now
share an explicit external primitive/error dispatch definition; its mathematical
contracts are unchanged.

The next section closes universal codec refinement and the pure captured tagging
functions within the model. General source/reader/compiler correctness, observer
provenance, the broader Shen evaluator and proof checker remain open. That increment supplied only forward refinement; the later six-stage work below
adds reverse result and divergence correspondence for the existing pure core. Chez compiler/runtime verification
and primitive implementation internals are deferred at the user's direction.

## Universal codec and artifact correspondence

[CODEC-CORRESPONDENCE](CODEC-CORRESPONDENCE.md) records 23 additional audited
proof goals. The exact decoded sealed encoder now terminates for all finite
supported datums and returns precisely `Wire.capture`, with decoder roundtrip
and concurrent-output correctness. Byte encoding covers every natural input and
count; strings cover every byte string; integer datums cover all Rocq integers.
These proofs use the actual captured target bodies and their private helpers.

The captured Shen `buri.kl-bytes` and `buri.kl-node` functions now implement the
typed protocol in the fixed helper model, for all finite syntax nodes. Composition
with the sealed codec recovers the original admitted syntax tree. The protocol's
existing numeral bound of 256 applies to that decoding theorem, not to the
encoder's integer domain. Four new source-reader regression examples, twelve
native adapter checks, four rejected adapter mutations and a packaging/stale-data
gate supplement these proofs.

The exact source parses independently into the expected three bodies. Observed
KLambda/Scheme pairs and sealed records are checked equal, and successful source
model evaluations agree with the instruction result for every supported datum
and source fuel. This is translation validation of this encoder artifact chain,
not a universal compiler theorem. Native observer/reader/IO truthfulness, the
boolean-aware bootstrap capture adapter and host activation remain unverified.
The pure tagging proof fixes its helper table; it does not freeze the current
global exporter in a running Shen process. Chez internals remain deferred.

## Bootstrap, captured observer effects, and upstream compiler pass

[OBSERVER-PROVENANCE](OBSERVER-PROVENANCE.md) adds 26 audited goals. The actual
boolean-aware `buri.native-bytes`/`buri.native-node` targets now have universal
model execution proofs and typed decoding roundtrip for the admitted numeral
profile. Booleans remain distinct from symbols. This closes their pure target
algorithm obligation, not the truthfulness of the self-capture process.

The captured `buri.install-observed` body is now executed in explicit state/effect
semantics. For arbitrary valid definition names/arguments/bodies and arbitrary
successful compiler/activation responses, the exact compiled target is activated
before the source/target record is read and prepended. A failed compiler or
activation response preserves prior records and makes no publication. Other
side effects, including stored arity, are not rolled back. These are conditional
execution proofs against specified external operations, not verification of
native host effects or a refinement theorem for the entire observer.

The captured entry is checked structurally for one source-read token, one parse
token, and the same lexical source variable flowing to parsing and snapshot
writing. This is an IO-plan check, not a proof that file IO is truthful.

The pinned upstream Shen compiler source is vendored with its exact Git blob
identity and license. The extracted, package-qualified `merge-nested-lets` pass
is recompiled/captured. Both transformation cases preserve arbitrary supplied
bindings/bodies. For the two-binding case with admitted subexpression decoding,
all pure evaluator outcomes and modeled state/effect traces are unchanged.
General compiler correctness remains open beyond this pass and profile.

This work exposed and fixed a model decoder defect: Scheme `and` returns its
last operand, so `(and 1 2)` returns `2`, not true. Three new Rocq regressions
cover empty, single and multiple operands; existing boolean-only proofs are
rechecked. There are 25 additional native checks, five new rejected mutations,
and three new literal/stale packaging checks.

## Checked writes and full binding-list preservation

[CHECKED-IO](CHECKED-IO.md) adds sixteen audited goals and fixes a native
counterexample: `write-to-file` returns its requested text under `*hush*` while
writing an empty file. Controlled encoder/constructor observers now use
`buri.checked-write` for all outputs. It writes, reads back and raises an error
on mismatch. Thirteen native IO cases include this counterexample, mismatch
rejection, observer rejection, empty-file correctness and recovery.

`CheckedFileIO.v` proves the actual captured wrapper against an arbitrary writer
which may lie, corrupt the file world, partially mutate it or fail. A successful
return implies that the requested path looks up to the requested text in the
final modeled world. Corruption is rejected; writer failures do not read back.
This removes the assumption that the writer's success return proves persistence.
It retains truthful reads, correct native equality/execution and stable context
as explicit contracts. It does not prove atomicity, durability, cleanup or future
immunity from concurrent file mutation.

`ObserverIO.v` additionally checks the source variable is bound once and all
three entry writes call the checked wrapper. `ObserverEffects.eval_with` now
allows a supplied effect handler while preserving the existing installer proofs.
The captures were regenerated; changed generated names are validated again.

`CompilerBindings.v` closes the previously open many-binding preservation case
of the source-pinned `merge-nested-lets` pass. Arbitrary-length lists, empty lists
and repeated binding names retain their decoded expression, every pure outcome
and every modeled effect trace. Stable subexpression decoding is an explicit
admission relation, with literal/variable/conditional/let construction lemmas.
A theorem links actual captured pass execution to that preservation result.
Other compiler passes and general Shen frontend/backend correctness remain open.

Two new tampering fixtures must fail proof compilation: bypassing comparison or
replacing the read-back call. Literal-package checks include the checked wrapper.
Underlying native reads, activation, observer concurrency and Chez internals are
not relabelled as verified by these new component proofs.

## Source-linked numeric, ordering, loader, and read-wrapper proofs

[CORRECTNESS](CORRECTNESS.md) defines the full correctness target and the
remaining six-part implementation sequence. Thirty-five additional audited
claims bring the inventory to 282. New source pins include the actual primitive
and override files, not ideal replacements.

`StockDivision.v` proves the parsed upstream division wrapper's branch behavior
for the admitted exact inputs and arbitrary rounding results. The existing
private exact helper now has signed floor-division correctness for all integer
numerators and positive denominators. Stock precision loss remains a failure of
the encoder's exact-halving requirement; whether it violates Shen's allowed
numeric semantics is not established. Negative denominators remain outside the
formal ratio profile, despite passing native numeric tests.

`OrderCallCorrect.v` proves captured fresh-name acceptance, collision exhaustion,
success implies absence, and preservation of existing symbol bindings under its
specified occurrence and constant-generator contracts. It also checks an actual
captured two-computation transformation and proves generic two-nullary-call
preservation for arbitrary modeled effects/errors, with adjusted evaluator fuel.
This is not preservation for arbitrary call inputs or higher-order operators.

`ObserverPipeline.v` executes the captured three-form loader and installer
together: arbitrary valid frontend results compile, activate and publish in
order. First/second frontend failures and third backend failure retain exact
completed prefixes; no rollback is claimed. The complete observer entry and
native compiler/activation correspondence remain open.

`IOReadCorrect.v` proves that the actual captured Shen read override constructs
the home-directory prefix and forwards the exact native read outcome/state/trace.
The remaining foundation is the Chez reader, stable home lookup, and native
execution correspondence. The theorem does not establish IO truthfulness by
assuming that the entire Shen wrapper was truthful.

Thirty-nine new native assertions bring native checks to 868 across fifteen
suites. Five additional rejected mutations bring the total to 57. Eighteen
orchestration regressions check literal/stale/error handling. All native samples,
ground captured transformations and universal formal statements remain distinct.
Full Shen/port correctness is still OPEN; Chez internals remain deferred.


## Six-stage refinement and a private congruence kernel

[SIX-STAGES](SIX-STAGES.md) records 65 additional audited goals (347 total).
The first-order effect evaluator now has completed-result fuel monotonicity,
environment congruence and fresh-binding preservation. Fresh administrative let
insertion handles arbitrary operands/argument tails and every modeled completed
outcome, state and trace, in both directions. Stateful noncompletion includes
external exhaustion and is not relabelled divergence.

The pure evaluator is exactly the empty-trace specialization. Reverse instruction
refinement now covers every non-exhausted result, including errors/unsupported,
and pure-model divergence correspondence holds in both directions. This closes
the old formal-core reverse gap, not native Chez execution correspondence.

The captured fresh-name loop supports changing/erroring stateful generators and
finite-supply progress under explicit symbol/count contracts. The actual
three-form observer loader has one complete outcome summary covering all nine
failure positions. Native division wrapper behavior is proved for arbitrary
input values and named primitive responses, with signed denominator normalization;
underlying primitive/representation contracts remain explicit.

The new executable Shen axiom-free congruence deriver agrees universally with the
Rocq checker on typed certificates. Rejecting raw admission is canonical, complete
for its declared profile, and semantically sound. It does not admit artifact rules,
verify the original EQ-1 induction kernel, or establish arbitrary business logic.
A separate captured constructor assembles exactly that private table with one
private equality helper. Exact activation wiring, seventeen imports, raw Scheme
identifier closure, scoped authority and model rebinding soundness are checked.
The producer builds/activates from the same literal-checked core records.

Native regressions exercise the private capsule under sequential and synchronized
hostile rebinding, without native eval of certificate payloads. There are 914
native checks across seventeen suites, 96 additional Rocq regression examples,
71 rejected mutations and twenty-two orchestration regressions. Native capture,
construction-context stability, primitive/representation and Chez contracts are
not silently discharged. Full observer entry, general KLambda/compiler preservation
and the remaining six-stage acceptance conditions stay open in
`spec/six-stages.json`; all six stages are explicitly partial.

The report collector captures child output through a pipe and writes the complete
log only after child exit. Regressions cover replaced/truncated logs on success
and failure; missing markers and failed child status still prevent a report.

## Parallel Shen-Scheme and Shen-CL work

The shared semantic obligations now have two implementation tracks. See
[SCHEME-PORT](SCHEME-PORT.md), [CL-PORT](CL-PORT.md), and the optional
[Coalton assessment](COALTON-ASSESSMENT.md).

`SchemePortMerge.v` extends the actual captured Scheme merge pass to arbitrary
successfully decoded sequential binding tails. It proves that the captured pass
produces a target with the same decoded expression, preserving all modeled
outcomes, state and traces. It introduces no new primitive oracle or custom axiom.
Decoding depth and admissibility remain explicit premises.

`CLPortGuard.v` defines a deliberately restricted CL AST semantics and proves
strict boolean behavior for every modeled input of the exactly admitted guard
body. `CLPortCapture.v` checks the captured body against that syntax. Conditional
continuations preserve their modeled observations; the actual Shen-CL compiler's
IF lowering is not yet proved. Object identity, formatting/error behavior and
SBCL execution remain contracts. The inert Shen adapter is executable and tested,
but its correspondence with the Rocq admission checker is not proved.

The native `make check-cl-port` gate separately regenerates the capture from
Shen-CL revision `4844072dde0208c3e4b99dcbfea58e4fdfd812e8`, compares both Rocq
and Shen data, exercises SBCL, and rejects three altered guard captures. This
requires a separate pinned checkout and SBCL; the default proof gate checks the
stored inert capture and does not claim fresh CL source regeneration.

Ten additional statements join the assumption audit (357 total). Native tests,
source capture and universal model proofs remain separate evidence. Neither port
is fully verified, and Chez, SBCL, runtime and ARM execution refinement remain
open. Coalton adds no theorem and is not used in the acceptance path.

## Wave A: shared KLambda semantics and observations (E2E-04, 05, 06 in progress)

[KLAMBDA-SEMANTICS](KLAMBDA-SEMANTICS.md) and [VALUE-MODEL](VALUE-MODEL.md)
describe nine new Rocq modules. `Observation.v` defines the common observation
vocabulary (IO request/response events including partial and failed reads and
writes, signals and cancellation, outcomes with structured errors and modeled
resource failure, coinductive divergence and reaction, and evaluator verdicts
as a separate type). Its refinement relations provably cannot hide errors,
failed writes or silent loops. `KLSyntax.v`/`KLValue.v`/`KLSemantics.v` give a
small-step semantics with heap, global value/function namespaces and explicit
continuations for all 10 canonical special forms and all 36 primitives; each
primitive has a named rule, and inexact arithmetic, printing and system error
text are explicit profile slots quantified over by every theorem.
`KLMetatheory.v`, `KLWellFormed.v` and `KLTail.v` prove progress, the exact
stuck states, determinism (with a functional environment oracle), well-formed
state preservation, a fuel evaluator that is sound, monotone and complete for
terminating behaviors, that divergence exhausts every fuel bound while
exhaustion does not imply divergence, and bounded-continuation divergence of
tail-recursive loops. `KLBridge.v` embeds the `Lambda.v` lexical fragment.

Forty additional statements join the assumption audit (397 total), including
three ground derivations from `KLExamples.v`. These are theorems about the
formal semantics only: `shen/klambda.shen` is not yet related to it (E2E-07),
no port is related to it, inexact numerics are unpinned, and native probes
recorded in VALUE-MODEL.md (including a Shen-Scheme `cond` fall-through that
returns a host void value) are sampled observations, not proofs.

## Release charter and obligation ledger (E2E-01/02, seeding E2E-35)

[RELEASE-CHARTER](RELEASE-CHARTER.md) adds a versioned charter
(`spec/release-charter.json`, v1), an obligation graph (`spec/obligations.json`),
and a Shen coverage checker (`shen/ledger.shen`). Both data files are planning
and bookkeeping data, not proof evidence. The charter records the existing pins
(PR117 overlay hash, Shen-Scheme v0.52 archives and source, Shen-CL `4844072d`
capture source, Coq 8.18). It also marks what is **not** pinned: SBCL, the Chez
version inside the host archive (identity only), the kernel source tree, the
ARM architecture/ABI/CPU features, the OS profile, a Linux AArch64 host archive
and compiler modes. It names 74 required features (16 provisional exclusions
with registered enforcement tests) and seven separately defined property kinds,
each with a semantics target and an owning package.

The graph harvests TRUST, TRUST-AUDIT, SIX-STAGES, STATUS and the port documents
into 97 obligations. The status counts are 8 discharged, 24 partial, 46 open,
13 assumed, 2 refuted and 4 foundation. Each obligation has one of four kinds:
model proof, implementation correspondence, artifact correspondence or
deployment identity. Every discharged obligation is a dependency-free model
proof. No implementation, artifact or deployment obligation is discharged.
Two genuine cycles (heap/GC and checker bootstrap) are tagged joint invariants
and can never be counted as discharged. The older `buri.obligations` inventory
maps entry-by-entry into the graph, and superseded or refuted statements are
retained as history.

The checker reads ledger bytes through an inert JSON reader. It enforces:

- owner and dependency coverage;
- an acyclic package plan;
- justified obligation cycles;
- evidence-kind rules: sampled, exhaustive-host and ground evidence cannot
  discharge universal obligations, and cited theorems must be in the
  `rocq/Audit.v` inventory;
- closure over open premises;
- honest package completion;
- a frozen required-feature fingerprint, so features cannot be silently dropped.

`tests/ledger.shen` adds 56 regressions to `make test`: 7 exclusion-enforcement
tests, 6 inert-reader cases, and real-ledger and hostile variants. These are
bookkeeping checks. They add no theorem and leave the 357-statement audit
unchanged. The checker itself is unproved, and theorem-to-obligation fit is
checked by name only. E2E-01, E2E-02 and E2E-35 are in progress, not complete.

## ARM foundation research gate (E2E-20, first experiment)

[ARM-FOUNDATION](ARM-FOUNDATION.md) records the first ARM experiment. It adds
no Rocq module or theorem, so the proven boundary and the audited statement
count (357 total) are unchanged. `(define buri-arm-add X Y -> (+ X Y))` was
compiled through each port's real generated code: Shen-Scheme v0.52's form on
Chez 10.3.0 tarm64le (the shen-scheme pin, cross-built here), and Shen-CL
`4844072d` on aarch64 SBCL 2.6.8. Its exact machine-code bytes are stored in
`ports/arm/` and were executed under qemu-aarch64; those runs are emulated
samples, not model evidence. isla traced the exact opcode bytes against the
Sail Armv9.4-A model. That is unchecked symbolic execution, trusting isla, z3
and the Sail-to-IR step, so it is not a Rocq theorem. The sail-arm v9.4 Coq
model elaborates under a separate Coq 8.18.0 with stdpp 1.10.0 and
coq-sail-stdpp 0.19 (24 min, 6.4 GB). The first decode lemma is not yet
proved, because the Sail decoder is monadic over the `SEE` register. Islaris
was not built: it
requires Coq 8.19.0 and lithium dev pins, and its package sources were
unreachable. The runtime calls are inventoried: Chez library `+`, `event` and
`doargerr`; SBCL `TWO-ARG-+`, `%DOUBLE-FLOAT`, `ALLOC-TRAMP` and the `brk`
traps. Incompatibilities are listed there. Package 20 remains in progress: no
instruction is yet checked against the ISA model in Rocq.

## Pinned and reproducible build (E2E-03, in progress)

See [BUILD](BUILD.md). `flake.nix` pins nixpkgs (nixos-24.11 revision
`50ab793786d9de88ee30ec4e4c24fb4236fc2674`, narHash in `flake.lock`), the
Shen-Scheme v0.52 release archive, the PR 117 overlay and the six Coq/OCaml
Ubuntu snapshot debs. Each is pinned by the same sha256 as `scripts/bootstrap`
or `rocq-packages.lock`. `nix build .#gates` runs `make test` and `make prove`
in the Nix sandbox with no network. `make manifest` and `make manifest-compare`
record and compare build identity: sources, tool payloads, the loaded runtime
libraries, commands, flags, environment, and `.vo`/`.glob`/capture outputs.

A host bootstrap build and a sandboxed Nix build of the same commit produced
byte-identical `.vo` files (228), `.glob` files, generated proof inputs,
captures and Rocq logs. The differences that remain are explained: coqc `.aux`
files (absolute path and timings), Shen `run time` log lines, the launcher and
glibc on each route, and recorded environment variables. Earthly `+test` was
executed and matched the host Nix test manifest. Earthly `+gates`, `+host` and
`+compare` are written but not executed. This is identity evidence only. It adds no theorem and does not change the audited count (357).
Shen-Scheme is a prebuilt binary trusted by hash. Rebuilding Shen-Scheme and Chez
from source, rebuilding Coq from source, pinning `/bin/sh`, and producing ARM
artifacts all remain open. aarch64-linux is declared in the flake but not built.

## Shen-CL actual conditional lowering (E2E-16, in progress)

`CLLowering.v` admits an inert byte-level capture of Shen-CL
`4844072dde0208c3e4b99dcbfea58e4fdfd812e8` `src/compiler.shen` (`emit-if`,
`optimise-boolean-check`, `optimise-boolean-sequence`, `emit-boolean` and the
package header) and interprets the admitted clauses; the lowering is not
re-implemented. Universal theorems (`optimise_sound`, `emit_if_refines`) show,
for every input, every CL world and every `compile-expression` function, that
each emitted `IF` evaluates its condition once and selects branches with Shen
Boolean semantics, preserving results, raised conditions, Boolean errors and
state. They assume the named `primitive_contracts` (owned by E2E-17, shown
satisfiable by `model_contracts`) and `qsafe`, which excludes quoted non-symbol
comparands: for those the optimizer's `EQ` rewrite disagrees with Shen equality.
Boolean-error diagnostic text is quotiented. `compile-expression`,
`bind-accessor-chains`, `emit-cond-clauses`, SBCL execution, the CL reader and
printer, and the package system remain contracts. The 34 Rocq-checked agreements
with the actual compiler run on the Shen host are sampled evidence, and the SBCL
contract samples in the opt-in gate are native samples; neither is a theorem.
Three altered stored captures (dropped guard, CL truthiness, swapped branches)
join the default proof mutations (74 total); the opt-in gate also rejects an
`EQ`-for-equality capture after fresh regeneration. Twenty-two additional
statements join the assumption audit (379 total).

## Shen-Scheme argument ordering and fresh names (E2E-15, in progress)

[SCHEME-PORT](SCHEME-PORT.md) records the first E2E-15 item. Twenty-eight
additional audited statements bring the inventory to 385 on this branch's
baseline. The actual captured `order-call` pass is executed on the effect
evaluator together with the actual captured Shen kernel 43.1 `occurrences`,
`reverse` and `not` (new pinned `ports/upstream/sys.shen`, `kernel_list`
capture, regenerated and diffed by the proof gate); these are no longer Rocq
oracles. `gensym` is quantified as an arbitrary stateful generator.

Universal theorems: every successful pass run follows the exact keep/lift
structure with names whose captured occurrence count is zero
(`order_call_success`, `fresh_success`); the reader only produces variables
occurring in the syntax (`decode_vars`) and is budget-monotone
(`decode_monotone`); and the produced syntax has exactly the same completed
outcomes, error payloads, final state and event trace, and the same
non-completion, as the input call, for arbitrary programs and operations
(`order_call_preserves`, `order_call_noncompletion`). Admission: an
application head, no `lambda` argument (no closures in the first-order
model), and bound variable arguments. One ground sample and a twelve-check
sampled Shen regression are separate evidence; four new mutants are rejected.

Open: termination/progress with the real generator, the identity of the boot
image's precompiled kernel with this recompilation, `kl:=`/assert-boolean
primitive contracts, composition with the other compiler passes, and native
Chez execution. E2E-15 is not complete.

## EQ-1 induction-checker correspondence (E2E-09, in progress)

The original EQ-1 kernel (`shen/kernel.shen`) and every helper it calls are
captured from the pinned image, one provenance profile per source file
(`eq1_base`, `eq1_equations`, `eq1_theory`, `eq1_kernel`), regenerated and
diffed by `make prove`, and decoded completely in Rocq. `EqualityInductionOracle`
proves that every value the Native evaluator returns is the value of a
fuel-free oracle semantics of the same bodies. Universally, the captured
helpers (sorting, contexts, substitution, rule lookup, zip, induction
hypotheses, resolution, replacement assembly, theory data) compute their
reference functions over arbitrary raw input. `EqualityInductionKernel`
defines a reference kernel that mirrors `kernel.shen` and proves it sound for
the standard model of BURI/ARITH-1, including structural induction over
`expr`; stale theories are rejected and no accepted output contains a false
equation. Ground derivations on the captured program show that acceptance
cannot reach search, normalisation or `eval`, and that injected rules,
forged `accepted` labels and ill-sorted theorems are rejected; agreement with
the reference kernel on those samples is sampled evidence only.

Not proved: that the captured recursive drivers and `substitution?`,
`instantiate`, `replace`, `goal?` refine the reference kernel (EQ1-DRIVERS);
`guard` semantics; numeric `=` and budget-spelling contracts; termination of
the captured kernel. See [EQ1](EQ1.md). The soundness theorem is therefore
about the reference kernel, not yet about the captured one.

Forty-seven additional statements join the assumption audit (404 total).

## Primitive and helper wrappers (E2E-17, in progress)

[PRIMITIVES](PRIMITIVES.md) records the first E2E-17 increment.
`spec/primitives.json` is generated by an inert Shen capture of the vendored
pinned port sources and is checked by `shen/primitive-matrix.shen`. It covers
114 entries: all 36 KLSyntax primitives on both ports and every registered
port primitive. Each entry names its exact implementation, either a
definition byte span or the inlining compiler clause, and a computed closure
down to 252 individually named host operations, each owned by one of
E2E-21..27. The matrix also has 101 named contracts: every primitive contract
assumed in the repository, including all 17 `CLLowering.primitive_contracts`
fields, the 30 `Native.primitive` operations and the profile slots.

Universal theorems are proved over the actual pinned definition bytes,
admitted by computed equality with a reviewed AST and regenerated and diffed
by `make prove`, under individually named host operation contracts:

- **Shen-Scheme.** `kl:=` refines `rule_equal` on first-order data, and
  equals the sealed and EQ-1 replacement `equal?` there (bridging the
  `kl:=` part of EQ1-NUMERIC). `kl:_scm.assert-boolean` makes the guarded
  `if` the KLambda `if` rule.
- **Shen-CL.** The Boolean wrappers discharge eight `primitive_contracts`
  fields at the arity the optimizer emits. `absequal` is structural equality
  on data. The optimizer's `EQ` rewrite is exact iff the quoted comparand is
  a symbol or NIL, which is exactly `qsafe`. `shen-cl.add`, `subtract`,
  `multiply` and `divide` are exact on all integers, and `divide` never lets
  a ratio escape.

Two divergences are now refuted obligations:

- Shen-Scheme's compiled literal `=` (`eqv?`) disagrees with `kl:=` on mixed
  exactness. This is a sampled observation on the host.
- Shen-CL's `(* 0 true)` answers 0. This is a theorem, and it is also
  observed on SBCL.

A further finding: the all-arity `pred_refines` fields are stronger than the
bodies justify.

Seven altered byte copies are refused (proof mutations 90). Open: vectors,
closures, floats, `numeric-equal`, 9 assumed `primitive_contracts` fields,
every `none` entry, and all host operations. E2E-17 is not complete.

## Shen-Scheme pass composition and the let/if/cond/equality branches (E2E-15, in progress)

The exact upstream `yields-boolean?`, `force-boolean`, `emit-symbol`,
`emit-let`, `emit-if`, `emit-cond`, `emit-cond-clauses` and
`emit-equality-check`, read inside the exact upstream package header, and the
kernel `element?` are new captures (`compiler_branches`, `kernel_element`),
regenerated and diffed by `make prove`. `SchemeBranches` proves exact
denotations of every captured emitter for ARBITRARY `compile-expression`,
`order-call` and other uncaptured operations: every completed outcome, final
state and compile-time trace equals a stated sequencing of sub-compilations
(literal tests compile only the selected branch; other tests are forced
boolean; equality selects eq?/eqv?/equal?/null?/fallback as the source says).
`SchemeCompose` composes the proved passes on the captured code:
`order_then_merge_preserves` (captured merge on the let around any successful
captured order-call output preserves outcomes, error payloads, state and trace
of the unordered let) and `let_clause_preserves` (captured emit-let, ordering
and merge: the let clause as `compile-expression` invokes it, with the two
uncaptured `compile-expression` calls as named premises); `strict_if` (forced
conditions keep the boolean domain and branch laziness);
`numeric_equality_preserves` (eqv? lowering through the captured order-call).

Two **confirmed port disagreements** are recorded as refuted obligations with
sampled counterexamples, not hidden: a cond with no true clause returns
`#<void>` on Shen-Scheme (profile: `XCondFail`; `cond_without_true_unread`
proves such emitted conds are outside the reader), and `=` with a literal
number lowers to `eqv?`, which disagrees with the `kl:=` path on mixed
exactness (`(= 1 (* 2 (/ 1 2)))` is false; through variables it is true).
Successors `OB-SCHEME-COND-ADMISSION` (open) and `OB-SCHEME-EQV-EXACT`
(partial, exact integers proved) carry the fix. Twenty sampled Shen checks
(two of them the counterexamples) and six new rejected mutants are separate
evidence.

Open: the `compile-expression` dispatcher (closures and `scm.` escapes keep
it outside the first-order reader), `unbound-symbol?` (its `,` symbol is
outside the capture codec), the boolean-yielding-head premise, the KLambda
profile to decoded Scheme relation, termination with the real `gensym`, boot
image kernel identity and native Chez execution. E2E-15 is not complete.

Twenty-eight additional statements join the assumption audit (522 total).

## Executable Shen evaluator refines KLambda (E2E-07, in progress)

The actual `shen/klambda.shen` (BURI/KL-PURE-1), as compiled and installed by
the pinned image, is captured (profile `e2e07_klambda`, all 26 definitions),
regenerated and diffed by `make prove`, and executed by the Native model with
the captured `base.shen`/`kernel.shen` helpers and the pinned runtime helper
templates. Universally (`klambda_refines`, `klambda_decided_terminates`): for
every program of the proved subset (literals, variables, `lambda`, one-argument
`apply`, `let`, `if`, saturated `+ - * < = cons hd tl cons? number? string?`,
`raise`, `trap`), every definition table, budget and Native fuel, a value
returned by the captured `buri.eval` is an evaluator verdict, and under every
pinned profile (no stack bound; system-error messages equal to the evaluator's
texts) `[returned v]` and `[raised m]` are terminating KLambda behaviors of the
translated program with the translated value or an exception of the stated
class, found by `KLMetatheory.run` and excluding divergence.
`[unknown evaluation-budget]` and `[unsupported closure-equality]` make no
claim; `[unknown host-error]` comes only from the guard handler of
`buri.evaluate` (`evaluate_shape`). Per-construct equations about the captured
bodies are proved by VM reduction with the callee oracle abstracted, which
keeps proof checking fast. Ground runs of the captured evaluator are separate,
ground evidence.

Not proved: the converse (E2E07-COMPLETE; false for closure-vs-data `=`),
`[global]`/function values (uncaptured `kl:length`), `freeze`/`thaw`,
unsaturated primitives, the Chez `guard`, and Chez-to-Native simulation. No
change to `shen/klambda.shen` was needed; the profile differences are listed
in [E2E-07](E2E-07.md). This is a theorem about the reference evaluator, not
about Shen-Scheme.

Thirty-three additional statements join the assumption audit (527 total).

## EQ-1 captured drivers refine the reference kernel (E2E-09, EQ1-DRIVERS)

Every captured KLambda driver of `shen/kernel.shen`, read from the decoded
capture `ports/eq1-kernel.bits` (not restated), computes the reference kernel
for every input: the guarded body of `check-bundle`, `bundle-h`,
`bundle-next`, `goal?`, `check-theorem`, `check-cases`, `check-case-bound`,
`check-steps`, `check-step-result`, `after-rewrite`, `instantiate`,
`substitution?`, `replace` and `replace-arg` (`EqualityInductionDrivers`). The
`buri.nat?` decimal-spelling chain is proved to decide exactly `0 <= z` on
integers (part of EQ1-NUMERIC). `EqualityInductionRefinement.drivers` composes
the bodies by induction on oracle fuel; `native_*` restate them for the
actual Native evaluator. `captured_bundle_sound`: whatever the captured
`bundle-h` accepts is valid in the standard model. `check-bundle` is a Chez
`guard`; its literal handler is pinned (`check_bundle_captured`) and its
meaning is the stated contract `guard_model`, under which
`captured_check_bundle_sound` and `captured_false_lemma_never_accepted` hold
for the captured code. All are universal partial-correctness theorems; the
technique is a directed symbolic evaluation with lazily exposed branches, so
proof terms stay small (the drivers module checks in about three minutes).
Five modified captured driver bodies are refused by Rocq.

Not proved: Chez `guard` semantics (EQ1-GUARD; `guard_model` is a contract),
termination (EQ1-TERM), numeric `kl:=` versus `equal?`, and Chez-to-Native
simulation. A theorem about the Native evaluation of the decoded capture is
not a theorem about Chez executing it. See [EQ1](EQ1.md).

Twenty-three additional statements join the assumption audit (517 total);
five driver mutants join the proof mutations (88 total).

## ARM byte-level proofs (E2E-20, Wave B, in progress)

[ARM-FOUNDATION](ARM-FOUNDATION.md) section 10 records two checked proofs.
Neither is in `scripts/prove`: each needs a separate toolchain and has its own
opt-in check. The repository's proven boundary, its Coq 8.18.0 pins and the
audited statement count (494 total) are therefore unchanged.

* **Model theorem, sail-arm Armv9.4 Coq model** (`ports/arm/coq/BuriArmAdds.v`,
  `scripts/check-arm.sh`; Coq 8.18.0, stdpp 1.10.0, coq-sail 0.19). For the
  captured Chez word `0xab010017` (`ADDS X23, X0, X1`, `kl:buri-arm-add+0x14`),
  it is an exact, universal-over-`pc` equation. The model's `__DecodeA64` is
  "read SEE; if SEE < 15 then write SEE := 15 and run the ADDS execute, else
  throw Error_Undefined". A second equation turns the execute into an explicit
  read-R0/R1, write-NZCV, write-R23 program. A corollary states that, under
  SEE < 15, coq-sail's `iTrace_match` admits the sequential trace with
  X23 := (X0 + X1) mod 2^64. The `SEE` premise is explicit; this model never
  resets SEE. Statements that mention the decoder inherit the model's three
  Coq-stdlib Reals axioms. The execute and arithmetic lemmas are closed. The
  check binds the word to the stored bytes and rejects a one-bit mutant. This
  covers one word, not fetch/PC update, memory, faults or branches.
* **Islaris theorem** (`ports/arm/islaris/buri_chez_add.v`). It runs in a
  separate Coq 8.19.0 + Iris + Lithium + Islaris environment,
  `nix/arm/islaris.nix`, whose dev pins come by exact commit from GitHub
  mirrors. For all fixnum-tagged a, b with no signed overflow, X23 = 2 and an
  aligned frame slot holding ra, the Chez fast path `+0x00..+0x23` (the
  captured bytes) reaches ra with X23 = a + b. The three slow-path branches are
  proved infeasible. The result is closed under the global context. It is
  relative to Islaris's semantics of isla traces: isla `b8e614bd`, and also
  `e9b5d945`, over the Armv8.5 IR under Islaris's EL2/MMU-off register
  constraints. It is not about the Armv9.4 Coq model and not about EL0 Linux.
  "Trace = architecture" is trusted to isla and z3.

Open: no bridge theorem connects isla traces and the Coq model. Proofs for a
call, store, fault, allocation stub and atomic are still missing, and so are
the SBCL code, fetch/execute and PC update in the v9.4 model, and the
EL0/MMU-on profile. E2E-20 is not complete.

## Shen-CL lowering contracts from captured bodies (E2E-16/E2E-17, Wave C)

The proven boundary moves in three ways. See [PRIMITIVES](PRIMITIVES.md) and
[CL-PORT](CL-PORT.md).

* **Narrowed record.** The nine predicate fields of
  `CLLowering.primitive_contracts` were stated for every argument count, which
  was a false requirement. Wrong-arity calls are never emitted, and the
  captured body cannot justify them: `CLContracts.all_arity_unjustified`, and
  `captured_all_arity_false` for the captured world. Each field is now stated
  at exactly the emitted arity. `optimise_sound` and `emit_if_refines` are
  re-proved with `sem_pred1`/`sem_pred2`. Every world admitted before is still
  admitted (`pred_refines_narrows`).
* **Discharge.** `rocq/CLContracts.v` connects CLLowering's relational CL
  model to CLWrappers' functional evaluator: a helper call's outcome is the
  result on which the fuel-indexed evaluation stabilises.
  `captured_contracts` proves every field for the world that runs the
  admitted `primitives.lsp` bodies, for every state type, every relation for
  unmodeled forms, every host table and every kernel relation satisfying the
  named records. Eight fields need no host premise at all. Nine are reduced to
  individually named contracts:
  - `cl_host_ops`: 16 SBCL operations, E2E-21/24;
  - `cl_kernel_ops`: compiled kernel `not`, `empty?`, `fail`, E2E-16.

  This includes, for every value and not only first-order data, the captured
  `absequal` against symbol, NIL, string and numeric literals, and
  `numeric-equal`. `discharged_optimise_sound` and
  `discharged_emit_if_refines` are the captured lowering theorems with only
  those contracts and `qsafe` left. They are universal theorems. The
  instantiation keeps fn_heads host operations pure and quotients
  fresh-condition identity.
* **Increment/decrement.** The pinned `shen-cl.increment`/`decrement` are now
  packaged and admitted. `step_refines_rules` proves them exact on every
  integer, assuming `cl_step_ops`.

Not proved: the host and kernel contracts themselves, `cf-vectors`, floats in
the arithmetic wrappers, `emit-cond-clauses`, `compile-expression`, the CL
reader and SBCL execution. A theorem about this CL model is not a theorem
about SBCL.

Twenty-four statements join the assumption audit (`rocq/Audit_Clcontracts.v`,
630 total). Two admission mutants and three restated-claim mutants join the
proof mutations (106 total). The matrix names 123 contracts.

## Native representation relations (E2E-21, Wave C, in progress)

[REPRESENTATION](REPRESENTATION.md) is the source-bound specification of the
Chez Scheme 10.3.0 tarm64le object representation. It covers fixnums,
immediates, characters, pairs, symbols, strings, vectors, flonums, bignums,
closures and code objects, records, ports, and the TC/frame/argument
registers.

The constants come from pinned inputs in `ports/repr/`:

* the upstream `cmacros.ss`, `arm64.ss`, `arm64.def` and `types.h`;
* the build-time `equates.h` and `machine.def` from the ARM lane's tarm64le
  build.

The inert `scripts/package-repr-layout.py` extracts them into the generated
`rocq/ChezLayout.v` and `rocq/SbclLayout.v`, which `scripts/prove`
regenerates and diffs.

New modules: `ChezLayout`, `SbclLayout`, `ChezWord`, `ChezRepr`, `SbclRepr`
(`rocq/modules.d/50-repr.list`). There are 45 audited statements
(`rocq/Audit_Repr.v`), all closed. Their kinds:

* **Universal theorems:**
  * fixnum encode/decode round trip, injectivity and surjectivity on tag-0
    words;
  * tagged addition `(fx x + fx y) mod 2^64 = fx (x+y)`, and no signed
    overflow iff `x + y` is a fixnum;
  * the representation relation `ChezRepr.rv` between KLambda values and
    words over a byte memory. It comes with a total tag decoder (`rv_classify`),
    kind uniqueness, pointer/immediate/fixnum disjointness, and a proof that
    void, unbound, eof, bwp and the GC markers represent no Shen value;
  * a word represents at most one first-order value (`rv_functional`);
  * pointer-field alignment, and car/cdr, string-ref/length and
    vector-ref/length reading the abstract components;
  * `shen_int_add_fast_path`: for words representing Shen integers, the
    fast path's tag test holds iff both are fixnums, and its overflow test
    holds iff the sum is.
* **Ground derivations:** the cmacros/equates/types.h/arm64.def agreement,
  the register layout, the SBCL source-versus-image agreement and the SBCL
  layout facts.
* **Sampled agreement:** one qemu tarm64le process (`chez_sample_agrees`).

The relation is about one memory snapshot. Closures, ports and conditions
enter through meaning parameters owed by E2E-22, E2E-27 and E2E-17.

**Islaris (separate Coq 8.19 toolchain, not in `scripts/prove`).**
`ports/arm/islaris/buri_chez_add_shen.v` derives the E2E-20 fast-path
theorem for X0/X1 holding fixnum words of Shen integers x, y with x, y and
x + y fixnums. It discharges the `(a|b)&7 = 0` and no-overflow premises. Its
result is that X23 holds the fixnum word of x + y. It is closed under the
global context. The EL2/MMU-off constraints, the Armv8.5 isla traces, the base
address, the X20 frame-slot premises and the continuation remain assumed.

**SBCL 2.6.8 arm64:** a specification table only (lowtags, widetags, slots,
registers, features); no relation yet.

**Found (sampled):** on Shen-Scheme v0.52, `(intern "12")` is the integer 12,
not a symbol, against the model's `rule_intern` (`tests/representation.shen`;
OB-SCHEME-INTERN-NUMERIC, refuted).

Four proof mutations join (105 total). They include the naive "two fixnums
never overflow" premise, which Rocq refuses. One gate test joins (27): the
extractor refuses a changed pinned input. One Shen suite joins (26).

Open, with owners recorded in `spec/obligations.json`:

* frames, closures, continuations and multiple values (E2E-22);
* symbols, globals, bignum normalisation and FFI (E2E-24);
* allocation and moving GC (E2E-25);
* ports (E2E-27);
* asynchronous ownership (E2E-28);
* flonum meaning and conditions (E2E-17);
* the EL0 profile of the Islaris result (E2E-20);
* that Shen-Scheme stays inside the relation (E2E-15);
* the whole CL relation (E2E-21).

E2E-21 is not complete.

## Port-fix lane: proved proposed upstream patches (Wave C)

Five unified diffs live in `ports/patches/` (see its README and NATIVE.md).
They target the pinned Shen-Scheme `8d261518` and Shen-CL `4844072d` files.
`make prove` re-applies them with pinned sha256 and patched blobs and
re-captures the patched definitions. These are theorems about the
**patched** code only. Stock Shen-Scheme and Shen-CL are unchanged, and
their obligations stay refuted.

* **Universal theorems** (`rocq/SchemePatched.v`):
  - The patched Scheme `emit-cond-clauses` ends every cond with no
    literal-true test in a `#t` clause holding the compiled
    `(simple-error "condition failure")`. Under the stated read premises, the
    cond is read as `(if T1 B1 (if ... E))`.
  - The patched numeric-literal `=` path is read as exactly
    `(kl:= d1 d2)`, so it agrees with `kl:=` on all values. Premise:
    `prefix-op` names `kl:=`.
* **Universal theorems** (`rocq/CLLoweringPatch.v`):
  - The patched CL `optimise-boolean-check` is test-equivalent to its input
    for every datum, with **no qsafe premise**. It holds for any `symbol?`
    oracle that answers true only on symbols.
  - The patched CL `emit-cond-clauses` always ends in a `T` clause, whose
    body is the compiled error when no source test is literally `true`.
* **Ground derivations:** stock CL `[]` and `[[false 1]]` emit no clauses.
* **Universal theorems** (`rocq/CLMultiplyPatched.v`): the patched
  `shen-cl.multiply` returns the exact product on integers. It raises on a
  non-number in either position. This is a profile choice: upstream keeps
  `(* 0 x) = 0` on purpose.
* **Sampled:**
  - Full Shen-CL images (SBCL 2.6.8), stock and patched:
    - `(* 0 true)` returns `0`, then raises after the patch.
    - `(eval-kl [cond [false 1]])` returns `[]`, then raises
      "condition failure".
    - The `lisp.` EQ case returns `no`, then `yes`.
    - The upstream suites pass with the accompanying test change.
  - Shen-Scheme v0.52 binary, with the patched emitters called directly (no
    rebuild): the cond raises, and `(= X 1)` with an inexact X is true.

New ledger entries:

- Discharged, about the patched code only:
  - OB-SCHEME-COND-PATCH
  - OB-SCHEME-EQ-LITERAL-PATCH
  - OB-CL-COND-PATCH
  - OB-CL-MULTIPLY-PATCH
  - OB-CL-EQ-REWRITE-PATCH
- Refuted, stock: OB-CL-COND-FALLTHROUGH and OB-CL-EQ-REWRITE.
- `lane_audits` lists `rocq/Audit_Portfix.v`, so the ledger audits lane
  theorems.

## Chez nanopass translation validation (E2E-22, Wave C, in progress)

[CHEZ-NANOPASS](CHEZ-NANOPASS.md) starts package 22 for Chez Scheme 10.3.0
tarm64le, the shen-scheme v0.52 pin, under Shen-Scheme's eval parameters. The
compiler stays untrusted. Twenty statements join the assumption audit in
`rocq/Audit_Nanopass.v`, and all are closed. Three proof mutants join the
mutation gate (104 total).

* **Inventory.** `spec/chez-passes.json` lists the pipeline that actually
  runs: the front end (expand, cpvalid, cp0/cptypes/cpletrec twice, cpcheck,
  cpcommonize), 40 nanopass passes, and 13 register-allocator sub-passes per
  lambda. It records languages, line ranges and conditions.
  `trace_pass_order` is a ground derivation of the traced order.
* **Grammars.** Rocq reads the pinned `np-languages.ss` and resolves every
  `extends`. It obtains exactly the grammars behind the generated inductive
  syntax for all 28 languages, including L15a-L16 (`np_languages_resolved`,
  ground derivation).
* **Captures.** Every traced pass output of real tarm64le Chez for
  `kl:buri-arm-add` is captured and reproducible byte for byte. The x86_64
  trace is a sampled agreement with it: identical up to
  `$np-expand-primitives`.
* **np-recognize-mrvs.** `check_recognize_mrvs_sound` is a universal theorem
  over a core semantics. It is parametric in primitive semantics and in the
  argument-evaluation order. Applied to the capture it gives a ground
  derivation.
* **Bytes.** `check_code_object_sound` is a universal theorem.
  `codegen_buri_arm_add_instance` is a ground derivation: the 152 captured
  bytes are exactly `np-generate-code`'s template with its three relocation
  windows rewritten by `arm64_set_abs`.

Ten same-language passes print identically. This covers the printed form only.

Open:

* 38 nanopass passes, the front end and register allocation are unvalidated.
* Only one function has been captured.
* The printed IR omits info fields (`OB-CHEZ-NP-PRINTER`, assumed).
* There is no aarch64 Shen-Scheme process.

`OB-CHEZ-COMPILATION` is partial and is not discharged.

## Termination: EQ-1 checker and Shen-Scheme ordering pass (E2E-09, E2E-15, Wave C)

Universal theorems, axiom-free, audited in `rocq/Audit_Termination.v` (31
statements; modules in `rocq/modules.d/50-termination.list`).

* **EQ1-TERM** ([EQ1](EQ1.md)). `EqualityInductionTermination.native_guarded_body_total`:
  for every theory `T`, bundle `B` and budget `N` whose numbers are integers
  (`idata B`, `numok N`), the actual Native evaluation of the decoded captured
  `check-bundle` guarded body returns exactly `r_check_bundle T B N` at some
  fuel and at every larger fuel. `captured_check_bundle_total` /
  `captured_check_bundle_decides` lift this through the stated `guard_model`.
  With the existing refinement theorems this is total correctness of the
  captured checker under Native. The fuel is existential (constructive proof),
  not a closed bound. Every helper the acceptance path calls is also total on
  its validated domain (`EqualityInductionTotalBase`, `EqualityInductionTotalTerms`).
  Ground derivation, not universal: `fraction_budget_unsupported` (a 1/2 budget
  makes Native reach an unsupported primitive, so the integer condition is
  needed).
* **Ordering pass progress** ([SCHEME-PORT](SCHEME-PORT.md)).
  `OrderCallProgress.order_call_progress`: with the counter-based gensym
  contract of pinned `sys.shen`, the captured order-call returns on every
  application call from every counter value. The composed preservation
  theorems no longer assume a successful run (`order_call_preserves_total`,
  `order_then_merge_total`, `let_clause_total`).

Not changed: EQ1-GUARD (the guard is the stated `guard_model`), the numeric
`kl:=` contract, gensym as a contract rather than a capture, and every
Chez-to-Native gap (E2E-32). A theorem about Native evaluation of the decoded
capture is not a theorem about Chez executing it.
Three proof mutations join the gate (104 total): a non-decreasing `member?`
recursion fails the inductive termination step (its unmutated control is
accepted), dropping the integer-budget condition is refused, and a gensym
counter that does not advance is refused.

## ARM decode coverage and the first trace-to-model bridge (E2E-20, Wave C, in progress)

[ARM-FOUNDATION](ARM-FOUNDATION.md) section 11 has the details. Nothing here
is in `scripts/prove`. The opt-in check is `scripts/check-arm.sh`, Part B. The
repository's proven boundary, its Coq 8.18.0 pins and the audit count are
unchanged.

* **One Coq for traces and model.** coq-sail 0.19 and the sail-arm
  `7d058164` Armv9.4 Coq model compile in the Islaris Coq 8.19.0
  environment: `armv9.v` takes 7 min at 6.4 GB. The recipe is
  `nix/arm/sail-model.nix`.
* **Decode equations (model theorems, universal over `pc`)** in
  `ports/arm/coq/BuriArmDecode.v`. They cover twelve more captured words: the
  rest of the Chez fast path (`cmp`, `b.ne` ×2, `orr`, `tst`, `b.vs`, `ldur`,
  `br`), the Chez store `str x0,[x20,#8]`, and the SBCL `ret`, `blr x10`
  (the call into ALLOC-TRAMP) and `brk #15` (trap). Each fixes the selected
  encoding, the SEE guard, every decoder register read (BRK reads
  `FeatureImpl`) and the exact execute call. Execute-side behaviour is not
  covered.
* **Bridge (model theorem relating trace and model)** in
  `ports/arm/coq/BuriArmBridge.v`. `chez_0014_bridge` takes the Islaris trace
  `a14.v` for ADDS at +0x14, the very file the Islaris fast-path theorem
  uses. From any register map holding the model's inputs, the trace runs to
  completion under Islaris's own `seq_step`, never blocking. Its final map
  holds exactly the model's AddWithCarry result in R23 and the model's NZCV
  in PSTATE. At the same time, the v9.4 model's decoder admits its unique
  register trace. The isla side (`a14_run`) and the bit-level lemmas are
  closed under the global context. The pairing is an Armv8.5-IR trace
  (isla `b8e614bd`) against the Armv9.4 Coq model. The theorem does not cover
  the trace's `_PC += 4` against the model's `__InstructionExecute` PC
  advance, nor the other eight words. Islaris's fast-path theorem therefore
  still trusts isla for every word except +0x14 and for the PC step.
* **EL0 / MMU-on.** Under an EL0 Linux (non-VHE) isla config, traces exist
  for 8 of the 9 fast-path words. The branches differ from EL2 by a
  top-byte-ignore split. `ldur` exhausted memory twice (resource-exhausted;
  no trace), so no EL0 proof exists.
* **coqchk of the model** passes: 3 min 18 s at 1.0 GB. The context axioms
  are the model's six external memory/sleep primitives and five Coq-stdlib
  axioms. None comes from Buri.

Open: execute-side proofs for the load, store, call, return and trap; an
allocation stub and an atomic; the bridge for the other eight words and the
PC step; any EL0 proof; and the SBCL fast path in Islaris. E2E-20 is not
complete.

## E2E-07 extended: globals, function values, freeze/thaw and the converse (Wave C)

`shen/klambda.shen` changed to agree with the agreed KLambda semantics:
structural equality follows `KLValue.kl_eq` (a function value is unequal to
data; equality of two function values is undefined and stays
`[unsupported closure-equality]`), `thaw` of a closure and application of a
thunk raise `arity`, `thaw` of a partial application returns it, and the
uncaptured `kl:length` is replaced by the captured `buri.fewer?`.
`make conformance` passes. Unsaturated `[primitive ...]` syntax is rejected at
admission: a recorded profile difference (`kl-currying` /
`prim-partial-application`, owner E2E-07), now checked by the ledger
(owner and registered enforcement tests), not a theorem. This supersedes
"no change to `shen/klambda.shen` was needed" in the earlier E2E-07 section.

Universal, axiom-free, about the recaptured evaluator run by the Native model
(`rocq/Audit_E2e07b.v`): `klambda_refines_ext` extends soundness to every
KL-PURE-1 construct (`[global]`, currying through `[function ...]` values,
`freeze`, `thaw`) for every well-formed definition table translated into the
KLambda global namespace, and states `[unsupported]` as the KLambda machine
going wrong; `klambda_complete` is the converse: every silently terminating
KLambda run of a subset term is matched, for every budget above its step count
and all large enough Native fuel, by `[returned v]`/`[raised m]` with the
corresponding outcome. The pure-subset theorems keep their statements.
Completeness fails, by design, for small budgets and for unsaturated
primitives (outside the subset). Open: E2E07-GUARD (Chez `guard`),
E2E07-NATIVE (Chez-to-Native simulation), E2E07-ADMISSION (admission
predicates versus the subset). This is about the reference evaluator, not
Shen-Scheme. Twenty additional statements join the assumption audit
(`Audit_E2e07b.count` 20); six proof mutations join the gate (107).

## Application contract logic BURI/KL-CONTRACT-1 (E2E-08, Wave D, in progress)

New: a contract calculus over the formal KLambda semantics
([CONTRACT-LOGIC](CONTRACT-LOGIC.md)). There are three distinct judgments:
Partial (step-indexed safety), Total (every path terminates) and Always I
(every emitted event satisfies I). Assertions cover values, stores and local
IO traces in the Observation vocabulary. Exceptions are postconditions.
Resource failure is admitted only as `ResourceOut` within a recorded policy
that covers the profile's limits. Heap framing uses explicit footprints.
Primitive call contracts are proved; host contracts are named premises.

Universal, axiom-free (`rocq/Audit_Contracts.v`, 59 lines, 47 universal):

* `soundness` (every rule), `rec_partial`, and `rec_total` (explicit nat
  measure).
* `total_meaning` and `partial_meaning` (KLMetatheory maximal behaviors under
  every answering environment, with divergence, reaction and going wrong
  distinguished), `total_run` and `partial_run`.
* `prim_spec_valid`, `io_spec_valid` and `write_byte_visible`.
* Refutations of dropped premises: `if_nonbool_premise_needed` and
  `unmeasured_recursion_unsound`.
* A recursive higher-order `map` with a mutable global counter
  (`main_mut_behaviors`). Its pure instance is transported to the captured
  `shen/klambda.shen` verdicts in the Native model (`contract_verdict_sound`,
  `contract_verdict_exists`).
* Certificate checker theorems (`check_identity`, `check_hyps_declared`,
  `check_total_measures`, `check_shapes`, `fits_rule_shape`, stale-identity
  rejections).

Ground (12 lines): the example certificate is accepted, and its mutants are
rejected (`ContractCertExample`). Sampled: `tests/contracts.shen` (the Shen
checker `shen/contract-cert.shen`, 19 cases agreeing with Rocq). Seven proof
mutations join the gate (134).

Open:

* OB-CONTRACT-RULES-COVERAGE: and/or/cond, multi-argument closure application,
  eval-kl, history-dependent temporal properties, signals, and liveness.
* OB-CONTRACT-CERT-SEM: an accepted skeleton yields a derivation.
* OB-CONTRACT-CERT-SHEN: the Shen checker refines the Rocq checker.
* OB-CONTRACT-TRANSPORT: mutable state is not in KL-PURE-1, so `main_mut` is
  not transported; E2E07-NATIVE remains open.

This is not a theorem about Shen-Scheme.

## Primitives: intern, string and vector-read bodies (E2E-17, Wave D, in progress)

Two new modules hold body proofs of the actual pinned definitions. The
bytes are packaged by `scripts/package-prims2.py` into `rocq/Prims2Sources.v`,
re-checked by `scripts/check-prims2-package.py`, read by `PortReader` and
admitted by computed equality. Every theorem below quantifies over every
host table that satisfies the individually named contracts. None of it is a
theorem about Chez or SBCL.

* **Universal theorems** (`rocq/SchemeIntern.v`):
  - Stock Shen-Scheme `kl:intern` has an exact denotation. On every name
    that is digit-led with length > 1, it returns the host `string->number`
    answer when that answer is a number, which represents no KLambda symbol.
    OB-SCHEME-INTERN-NUMERIC therefore stays **refuted**. Elsewhere, stock
    and patched agree, so OB-SCHEME-INTERN-ADMISSION is now partial: the
    admission choice itself is still open.
  - The proposed patch `ports/patches/shen-scheme-primitives.diff` returns
    `#t`, `#f` or the symbol of the name for **every** string, and refines
    `rule_intern` (OB-SCHEME-INTERN-PATCH, about the patched code only).
    The compile-time fold of a literal `(intern S)` is covered only in a
    binary rebuilt with the patch.
* **Universal theorems** (`rocq/CLStrings.v`):
  - The captured Shen-CL `|pos|`, `|tlstr|`, `|n->string|`, `|string->n|`,
    `|<-address|` and `|intern|` refine their KLambda rules on their stated
    domains (OB-CL-STRING-PRIMS). Bounds and out-of-range calls raise
    exactly where the rule throws.
  - New contracts: `cl_string_ops`, `cl_vector_ops` and `cl_intern_ops`. The
    last one includes the uncaptured `shen-cl.process-intern` LOOP body as
    the named contract `process_plain`.
  - **Two divergences**, proved for every contract-satisfying host:
    `string->n` raises on strings of length >= 2 where the rule returns the
    first code point (OB-CL-STRING-TO-N-UNIT, refuted), and `n->string`
    returns a string on surrogates where the rule is a domain error
    (OB-CL-N-TO-STRING-SURROGATE, refuted). Shen-Scheme agrees with the
    rule in both cases (sampled).
* **Sampled:** `ports/prims2-native-samples.shen`, run on both pinned ports.
  Shen-Scheme host samples are in `tests/primitives.shen`. The `intern`
  upstream draft is `docs/UPSTREAM-ISSUES-INTERN.md`, not filed and only
  self-reviewed. It includes a Shen-CL intern collision,
  `(= (intern "a#b") (intern "a_hash1957b"))`, which is sampled only.
* **Matrix:** seven `none` entries are now `proved`: `shen-scheme:intern`,
  and `shen-cl:` `intern`, `pos`, `tlstr`, `n->string`, `string->n` and
  `<-address`. There are 27 new named contracts (150 in total).
* **Gates:** 26 statements join the audit (`rocq/Audit_Prims2.v`,
  `Audit_Prims2.count` 26). Seven proof mutations join the gate (134).
* **Open:** Shen-Scheme `str`, `pos`, `tlstr`, `n->string`, `string->n` and
  `absvector` / `address->` / `<-address`. These are compiler clauses that
  inline Chez operations and stay contract-assumed, or `kl:str`, which uses
  a `lambda` outside the decoder. Also open: Shen-CL `str`, `cn` (a DEFUN
  with a `declare` form), `absvector`, `address->` (SETF), code points >= 256
  in `n->string`, and the heap-vector correspondence premise of
  `<-address` (E2E-21).

## E2E-21 SBCL arm64 representation and the E2E-21 host operations (Wave D)

SBCL 2.6.8 arm64 now has representation relations, from the pinned layout
(`rocq/SbclLayout.v`): `SbclValues.kv` for KLValue values (one memory
snapshot, vector locations, an interned-symbol table, meaning parameters for
procedures, streams and conditions) and `SbclHostOps.cv` for the CL-model
values of CLLowering. NIL's list/symbol duality is taken from the pinned
genesis.lisp: Shen `[]` is NIL, SYMBOLP is true on it and on both Shen
booleans, and Shen `false` is CL true; the word of a Shen boolean also
represents the symbol of its name, so the KLValue relation is not a function
on words (the CL-model relation is, `cv_functional`).

The ten E2E-21 fields of `CLContracts.cl_host_ops` (EQ, TYPEP FIXNUM,
INTEGERP, NUMBERP, CONSP, STRINGP, ARRAYP, SYMBOLP, NOT, NULL) are inline
type tests in the pinned image. Their raw instruction words, compiled for an
untyped argument and read from the code objects under qemu-aarch64, are an
image capture (`ports/repr/sbcl/sbcl-2.6.8-arm64-type-tests.capture`,
packaged into `rocq/SbclTypeTests.v`). Rocq decodes them with a small A64
transcription (`rocq/SbclA64.v`, a trust boundary) and proves, universally
over registers and memory, the word-level test each window decides
(`SbclTests.*_window`); ground checks tie the windows to the standard entry
and return frames, show STRING=, EQUAL, EQL and = are full calls, and match
the header tests against the define-type-vop type codes of the pinned
sources. `SbclHostOps.e2e21_machine`/`eq_machine` then show the code returns
exactly the contract answers on every represented value, and
`sbcl_optimise_sound_e24`/`sbcl_emit_if_refines_e24` restate the CL lowering
theorems with only the six E2E-24 contracts (`cl_e2e24_ops`) and
`cl_kernel_ops` left. Not covered: type-specialised variants and the Shen-CL
call sites (OB-SBCL-INLINE-TESTS), frames, GC, symbol names, Shen-CL staying
inside the relation. OB-CL-HOST-OPS is narrowed to the E2E-24 fields;
OB-NATIVE-REPR-SBCL is partial. Seventy-two statements join the assumption
audit (`Audit_Sbclnative.count` 72); five proof mutations join the gate (132).
E2E-21 stays in progress.

## Chez primitive expansion and an info-carrying IR dump (E2E-22, Wave D, in progress)

Details: [CHEZ-NANOPASS](CHEZ-NANOPASS.md) sections 8-11. One function
(`kl:buri-arm-add`) only; E2E-22 is not complete.

* **Trusted dumping tool, not proved.** A three-line printing patch to the
  Chez 10.3.0 tracer (`ports/chez-np/patches/np-trace-raw.patch`) prints the
  nanopass raw unparse, with every info field, after each pass. This is the
  new assumed obligation `OB-CHEZ-NP-RAW-DUMP`. It supersedes
  `OB-CHEZ-NP-PRINTER` and is narrower: in L1-L14 nothing opaque remains but
  `#<void>`; uvar, label and register internals, L15a/L16 live-info and
  assembler procedures, and the register-allocator sub-pass outputs stay
  unprinted (`raw_opaque_census`, `raw_coverage`, ground derivations). That
  the patch leaves compilation unchanged is **sampled agreement** only (the
  stock-format output is unchanged except the block record-type uid, exactly
  as for an unpatched rebuild; `raw_codegen_same`).
* **Universal theorems** (`rocq/Audit_Chezprim.v`, 31 statements, 7
  universal): `check_raw_sound` (raw L4/L4.5 reading with info fields);
  `check_expand_plus_sound`, `plus_expansion_fast`, `plus_expansion_slow`
  (the `$np-expand-primitives` fixnum fast path for two-argument `+` over a
  stated word-level semantics, under H_fix and H_lib, the new assumed
  `OB-CHEZ-LIB-PLUS`; the fast path needs neither); `sort_refs_perm`,
  `check_block_order_sound` (np-optimize-block-order! changes block-list
  order only).
* **Ground derivations**: np-suppress-procedure-checks validated with its
  `check?` changes (the stock printer hid them); np-recognize-mrvs and nine
  identities re-checked on the raw form; `$np-expand-primitives` validated on
  the `+` clause; `expanded_fast_path_shen`: the L9 fast path returns
  `ChezWord.fx_enc (x + y)`, the value `buri_chez_add_shen` proves in X23;
  np-optimize-block-order! validated.
* **What does not connect**: the front end, L9 to L16 (calling convention,
  the register allocator, instruction selection) and the instruction
  encoding are unvalidated. The L9 term and the Islaris bytes agree only in
  statement, not by proof. The `main` clause's `$set-top-level-value!`
  expansion is unvalidated.
* Five proof mutations join the gate (132).

## ARM fast path: eight words bridged both ways, the PC step (E2E-20, Wave D, in progress)

Details are in [ARM-FOUNDATION](ARM-FOUNDATION.md) section 12. Nothing here
is in `scripts/prove`. Everything is checked by the opt-in
`scripts/check-arm.sh` Part B (Coq 8.19.0 with Islaris and the sail-arm
7d058164 Armv9.4 model), and the audit count does not change.

* **Sequential semantics** (`BuriArmSeq.v`). This is a universal theorem,
  closed under the global context. It reads the model's `iMon` trees against
  its own register record, and proves that reading equivalent to coq-sail's
  `iTrace_match` over a single-threaded register file.
* **Model IFFs on eight words** (`BuriArmFastPath.v`). These are universal
  over `pc` and the register record. For `cmp`, both `b.ne`, `orr`, `tst`,
  `adds`, `b.vs` and `br x10`, the model's decode and execute have exactly
  one sequential behaviour, given as the model's own write sequence. The
  premises are SEE below the guard, and for the branches the stated EL2
  configuration. Each IFF carries only the decoder's three Coq-stdlib Reals
  axioms.
* **PC step** (`BuriArmPC.v`). `__InstructionExecute` contains, by
  conversion, the model's PC advance. Its behaviour is _PC := _PC + 4 when
  __BranchTaken is false, and no change when it is true. The rest of
  `__InstructionExecute` is not proved.
* **Bridges** (`BuriArmFastPathBridge.v`). These are closed under the global
  context. For each of the eight words and its exact Islaris trace, and for
  any model and isla states that agree on R0..R30, _PC and PSTATE.NZCV:
  * the trace has a complete run;
  * every complete run agrees with the model's unique result after the
    model's PC step.

  This is both directions of the bridge. `chez_0014_exact` states the ADDS
  converse as one theorem. The branch traces' `AssumeReg` configuration and
  __BranchTaken = false are stated premises.
* **EL0 `ldur`** is still resource-exhausted. It was retried with Islaris's
  X20 constraint. Both runs died at the 7 GiB cap: the default-threads run at a
  peak RSS of 7,100,404 kB, and the `-T 1` run at 7,148,272 kB. So there is no
  trace. The top-byte-ignore premise for an EL0
  statement, ra[63:56] = 0, is recorded but not used, because no EL0 proof
  exists.

Open: the load at +0x1c (its trace and its model execute path through
translation and `MemRead`) and the store; the rest of
`__InstructionExecute`; an EL0 trace and proof; the allocation stub, an
atomic, and the SBCL fast path. The Islaris theorem still trusts isla for
the load and for the configuration premises. E2E-20 is not complete.

## Shen/JIT lane (E2E-37, in progress)

[SHEN-JIT](SHEN-JIT.md) adds a Rocq profile and an executable bytecode semantics for one RV64 build, pinned at
release 0.6 (`934cfa5`, re-pinned from 0.4 on 9 November 2026), and `rocq/KLPort.v` adds per-port options to the KLambda semantics, with a proof that the agreed options
are exactly `KLSemantics.next`, so the existing lanes are unchanged. Seven hundred and four statements are in the assumption audit
in `rocq/Audit_Jit.v`, all about the models (527 on `p2/int` `da4b545` before r21-emit-spec-land: 523 at `f42d6c4` and 4 from r21-image-lane's `JitImage`, below; 177 added on the r21-emit-spec-land branch, of which 161 come from `p2/r1-emit-spec-merge`: 92 added by emit-spec: the family hooks' map and all lemmas, the hand-written
nested `Comp_ind'` of `rocq/JitEmitRel.v` and of its non-empty test copy with `suffix`, `comp_embed`, `pmapx_pmap`,
`frame_prim_pmap`, `trap_has_handler`, `VR_VRh`, `VRh_no_partial`, the old invariant's embedding at any `mu` that relates the
store's cells and globals (`kont_embed`, `sm_embed`, `ms_embed`), sanity lemmas for each new relation (`HK_length`,
`do_body_second`, `storerel_nil`, `env_ok_inhabited`, `ev_of_time`, `TRun_0`, `Out'_not_stuck`, `value_bound`, `value_unbound`, the six
`Sim*_of_sim'`, `Ends'_final`, `EndsSrc'_final`), the old-fragment bridges (`srun_nil_sstar`, `trun_nil_tn`, `tn_tstar`,
`ms_entered`, `entered_embed`) and the three old-fragment corollaries (`*_old_of_new`: the old conclusions at `mu = []`, from the new
statements plus a reflection obligation, which r1-emit-spec-merge refutes in Rocq, `old_reflect_false`, so they are vacuous); 34 added by
r1-emit-spec-merge: `get_time_agree`, the refutation and its parts, `gvals_needed` and the `dv_*` divergence Examples behind each
narrowing; 9 by its fix round 2: the `*_old_of_new'` corollaries from the catch-up reflection `old_reflect'_statement` (stated, NOT
proved, so they recover nothing yet), `cx_catch_up` and its parts, and `dv_eq_cycle*` (= on a cycle: the source goes wrong, the bytecode is stuck);
15 by its fix round 3: `old_reflect'_silent` (an old-fragment run is IO-free), `old_reflect'_ends` (the reflection's end conjunct,
proved), `old_reflect'_iff_core` (what remains of `old_reflect'_statement` is exactly `old_reflect_core_statement`, the catch-up
of MS' to MS; NOT proved, truth UNKNOWN), `old_reflect_src_of_fundamental` (a reduction to the fundamental property, which
r1-kref-fund has since proved), the `*_old_statement` targets from the old theorems (a sanity check only) and six run-determinism helpers;
11 by its fix round 4: `old_reflect_src` (`old_reflect_src_statement`, proved from
`JitKRefFund.fundamental`), `call_preservation_src_old_holds`, `call_preservation_src_old_of_new''` (the src corollary with
`old_reflect_src_statement` discharged; it still waits on `call_preservation_src'_statement` and `old_reflect'_statement`),
`preservation'_of_noenv`, and `env_ok_needed` with `resp_ok_bound_needed`, `noenv_false_at` and four parts (`gt_sm`, `gt_ms`,
`gt_next`, `gt_trun_none`): `preservation'_statement` without `env_ok` is false, so the premise is necessary at statement level;
and 16 added by r21-emit-spec-land itself, the proved emit lemmas the audit had left out (`menv_embed`, `doner_embed`,
`argsat_embed`, `paramat_embed`, `ce_C`, `ce_T`, `ce_S`, `ce_W`, `ce_A`, `fp_embed`, `funrel_embed`, `notrap_frames`, `pbij_nil`,
and the nested test's `suf_refl`, `suf_cons`, `suf_app`). Among the 523 of `p2/int` `f42d6c4`:
14 by r1-kref-fund (below);
7 by r1-compat-call (below);
16 by r1-fv-mutants (below); 27 by kref-ctl, KRef's control compatibility lemmas in `rocq/JitKRefCompatCtl.v`; the back-end statements of `rocq/JitEmitInv.v`
are stated, not proved, and a first version of them was false (counterexamples recorded in `rocq/JitEmitKont.v`'s `frame_prim`
and in `rocq/JitEmitInv.v`'s `resp_ok`), see [SHEN-JIT](SHEN-JIT.md)). Eighteen are the port-primitive option (`port_prim`, a ninth field of
`port_rules`, off in both `agreed_rules` and `jit_rules`) and a proposed meaning for 18 of the 35 port primitives the
v0.6 normal form calls (`jit_port_prims_proposed`, with a sanity lemma for each; not wired in, pending a decision,
`OB-JIT-PORT-PRIMS`). The five added at 0.6 state `shen-jit.write-bytes`, the read-error raise
and `n->string`'s UTF-8 rule, which 0.6 changed (`write_bytes_io`, `write_bytes_empty`, `read_byte_error_raises`,
`n_to_string_utf8`, `jit_n_to_string_agrees`). Stage 0: 148 of 955 kernel definitions accepted by the stage 0 source judge at 0.6 (111 before `=` against a symbol constant was admitted). The 807 others are listed in `tests/shen-jit/stage0-residuals.txt`, generated from the Rocq judge verdicts, each with a census first blocker and an open ledger entry; four residual classes are decisions for Reuben, each a named residual by default (docs/SHEN-JIT.md, Decisions for Reuben). Some relate the bytecode to KLambda for the fragment the lowerer relation
admits: `preservation`, `related_progress` and `call_preservation` (`rocq/JitLowerThm.v`) relate runs of
`KLPort.step_r (jit_rules sealed) jit_profile` to runs of `JitBytecode.next`, with the end case tied to the bytecode's
final machine (`Ends_final`), and `chk_sound` and `check_fn_sound` make the per-definition checker establish that
relation. They relate the bytecode to the expression `lower.shen` emits code for, after `share` and `norm`, not yet to
the source body, and nothing relates either model to machine code. Three of them (`OB-JIT-SYM-INJECTIVE`) make a symbol its name: `sym_of_text` is injective on
every text, so distinct KLambda symbols are distinct machine symbols; the `ShenJitSymBase256` mutant, the old base-256
numeral, is rejected. `p_eq` admits `=` against a safe constant. Thirteen are about the
refinement relation for the lowerer's front passes, and the composition of two front links with `call_preservation`,
proved as an implication from the relation's fundamental property, which is now proved outright in
`rocq/JitKRefFund.v` (below; `OB-JIT-LOWER-FRONT` stays open for the front-link checkers).
Since K00 their statements are in `rocq/JitKRef.v` and their proofs in `rocq/JitKRefGround.v` and
`rocq/JitKRefCompose.v`; `rocq/JitLowerEquiv.v` keeps the old qualified names as abbreviations, so the audit names
and counts are unchanged. `JitKRef.v` also states, without proof, the index-local interface the fundamental property
will be proved through (`fv`, `fund_below`, `fund_gen_statement`, `PrimOutRel`, `prim_compat_statement`).
Twenty-seven are in `rocq/JitKRefCompatCtl.v` (branch `p2/kref-ctl`, rebased onto `p2/int` in branch `p2/r1-kref-ctl-merge`): the
JitKRef statements `compat_lit`, `compat_var`, `compat_let`, `compat_if`, `compat_and`, `compat_or`, `compat_cond`, `compat_type` and
`compat_defun`, closed, with their ERel-level lemmas. Trap: `compat_trap_lt` takes `fund_below k` and `prim_compat_statement`
(a handler may be a partial primitive), and `compat_trap_of_fund` derives `compat_trap_statement` from `prim_compat_statement`
and `fund_gen_statement`. With `JitKRefPrim.prim_compat` on the integration branch, `AppExn_fb` (applying a handler to an
exception) and `compat_trap_fb` (trap at index k, the corollary `compat_trap_lt prim_compat`) take `fund_below k` as their only
hypothesis, and `compat_trap_of_gen` gives `compat_trap_statement` from `fund_gen_statement` alone. Mutants
`ShenJitKRefCondSwap` (compat_cond with the target's clauses reversed), `ShenJitKRefTrapNoPrim` and `ShenJitKRefAppExnNoPrim`
are rejected (rewritten by r21-mutation-hygiene: TrapNoPrim restricts AppExn to non-primitive handlers and is rejected at
`KRel_KApply_exn`; AppExnNoPrim weakens AppExn_of's premise to equal-argument primitive outcomes and is rejected in its
primitive case; both rejected proofs of true statements). Not the fundamental property, so
`OB-JIT-LOWER-FRONT` stays open.
Sixteen are in `rocq/JitKRefFv.v` (branch `p2/r1-fv-mutants`, merged into `p2/int`): `scoped_fv`
(`scoped g e = true -> forall x, In x (fv e) -> In x g`), by a nested induction on expr (`expr_ind'`); `fv` against
binders (`fv_lam_iff`, `fv_let_iff`; a defun's body is scoped by its parameters, `scoped_defun_fv`) and the cond and
application lists (`fv_cond_iff`, `fv_app_iff`, `fv_call_iff`); `fund_below`'s scope condition from `scoped`
(`fv_scope_of_scoped`), to a lambda's or let's body with the binder bound on both sides (`fv_scope_lam_body`,
`fv_scope_let_body`) and to subterms (`fv_scope_cond`, `fv_scope_app`, `fv_scope_call`); and the index induction
(`fund_below_S`, `fund_below_all`, `fund_gen_of_step : (D_wf -> forall k, fund_below k -> fund_at k) -> fund_gen_statement`).
Not `fund_gen_statement`: its step needs every compatibility lemma at index k (`compat_call_lt` is now in `JitKRefCompatCall.v`, below), and that step is not yet assembled. Four mutants of the
index-local interface's definitions in `rocq/JitKRef.v` are rejected: `ShenJitKRefFundBelowLe` (`fund_below` over j <= k;
`fund_below_0` fails), `ShenJitKRefFvLamUnfiltered` (fv of a lambda keeps its binder; `scoped_fv` fails),
`ShenJitKRefPoutThrowAny` (`PoutRel` relates any two exceptions; `pout_obs` in JitKRefCompatClo fails) and
`ShenJitKRefPrimOutAnyIO` (`PrimOutRel` without the same IO request; `call_rel` fails). The earlier
`ShenJitKRefAbsvectorNoWext` and `ShenJitKRefEqBudgetFree` mutate proofs in JitKRefPrim.v, not `PoutRel`'s or
`PrimOutRel`'s text, so they did not cover those definitions. Mutation pin 198, audit count 242 on that branch.
Seven are in `rocq/JitKRefCompatCall.v` (branch `p2/r1-compat-call`, merged into `p2/int` after `p2/r1-fv-mutants`): compat_call. `compat_call_lt` gives a named call at index k
from `fund_below k` alone (through `JitKRefCompatClo.call_rel` and `app_rel`, with `JitKRefPrim.prim_compat`; no `D_wf`),
`compat_call_refl_lt` its reflexive scope form, and `compat_call_of_fund` gives `compat_call_statement` from
`fund_gen_statement` alone. Mutant `ShenJitKRefCallNoTable` (SRel and GStore
without the function-table equality) is rejected at `JitKRefCompatClo.call_rel`. That mutant is a rejected proof only;
`rocq/JitKRefCallNoTableCex.v` (r21-mutation-hygiene, 4 audited statements) refutes in Rocq call_rel's statement with SRel's
table clause dropped (`call_rel_no_table_refuted`, unmutated VRel/KRel/fund_below), `cx_tables_differ` proves the
counterexample's two tables differ, and mutant `ShenJitKRefCallNoTableCexTable` is rejected (by computation: it tries the
restored clause with `vm_compute; reflexivity`). r21's mutation pin 230 is computed (229 + 1), not measured: `make report` cannot
run under the build rule (buri-lps is aarch64 with Rocq 9.3 only; the bundled Coq 8.18.0 that `scripts/prove` requires is an
amd64 binary with no loader there), and a diagnostic run outside buri-lps at `dae16a0` exits 2 because `make prove` fails on
`rocq/JitEqBudgetStep.v` (a p2/int file r21 does not change) under Coq 8.18 before the mutation suite runs. The full
`scripts/proof-mutations` suite is therefore unrun; only its Shen/JIT part (tests/mutate-shen-jit.py) was run, under Rocq 9.3. Not
`fund_gen_statement` or the fundamental property, so `OB-JIT-LOWER-FRONT` stays open.
With both merged: mutation pin 199, audit count 249.
Fourteen are in `rocq/JitKRefFund.v` (branch `p2/r1-kref-fund`, built on `p2/int` at `17379dc`): the fundamental
property, option A. `fund_step` (`D_wf -> fund_below k -> fund_at k`, structural induction on expr, one case per
constructor from the compat lemmas: ERel_sval and ERel_throw_both for literals and variables, ERel_let with `body_at`,
ERel_if, ERel_and, ERel_or, ERel_cond, ERel_type, ERel_trap with AppExn_fb, ERel_defun, compat_lambda_lt,
compat_freeze_lt, compat_app_lt with prim_compat and compat_call_refl_lt), `fund_gen` (`fund_gen_statement`),
`fund_at_all`, `EnvRelAll_scope`, `fundamental` (`fundamental_statement`), `KRef_refl`, `compat_trap`, `compat_app`,
`compat_call`, `store_refl`, `adequacy` and `call_preservation_src` (`call_preservation_src_statement`, unchanged), each
Closed under the global context with no premise beyond its statement's own. store_ok is carried beside SRel as a
premise (SRel_lok_refuted rules out deriving it); KRef's treatment of the `=` budget is unchanged. Every
`*_statement` of `rocq/JitKRef.v` now has a closed proof. Mutants `ShenJitKRefFundNoTrapCase` and
`ShenJitKRefStoreReflNoStoreOk` are rejected. `OB-JIT-LOWER-FRONT` stays open: its completion evidence also asks for
front-link checkers proved to establish KRef, which no file proves yet. Mutation pin 201, audit count 263 on `p2/int`
(238 and 424 after the merge into `p2/r1-emit-spec-merge`). Source
judge: 148 of 955 as recorded on `p2/int` (this change adds no judge rule; the judge was not rerun for it).
Two hundred are KTerm's (branch `p2/r1-term`, built on `p2/int` at `5779555`; `OB-JIT-LOWER-TERM`, precisely stated,
partially discharged): `rocq/JitKRefTerm.v` (`step_nr_sub`, `srun_nr_sub`, `eq_depth_r_nr`, `next_r_nr`, `om_step`,
`om_srun`, `e_oom_runs`, `KTerm_omega_refuted`), `rocq/JitKRefTermThm.v` (`KTerm_refl`, `KTerm_fundamental`, fourteen
`KTerm_compat_*` lemmas, `KTerm_adequacy`, `KTerm_diverges`, `KTerm_compose`, `ObsT_red1`, `ObsT_red`, `ERel_red`,
`ERel_red_same`, `ERel_red_let`, `_if`, `_cond`, `_type`, `_call`, `SRel_with_cell_r`, `ERel_red_app_lam`, `atom_rel`,
`KTerm_lambda_app`), 40 in all, and 160 theorems of the JitKTerm copies (every KRef proof-file theorem that Audit_Jit
audits, renamed, less `srun_nil_Sstar` and `call_preservation_src`, plus the copies' remaining Theorems). `KTerm g e0 e` is `JitKTerm.KRef g e e0`, KRef's relation over the resource-free rules
`jit_rules_nr`, read backwards: every resource-free terminating run of the source is matched by a resource-free one of the
target. Mutants `ShenJitKTermResourceSteps` and `ShenJitKTermLamAppIdKey` are rejected. Open: the front-link checkers
establishing KTerm, the other front rules' rewrite lemmas, and the binding to JitEmitInv (no statement for it: JitEmitInv
is not on `p2/int`). Mutation pin 203, audit count 463. Stage 0 check in the branch's lane run (SKIP_DIFF=1): 148 accepted of
955, as recorded (no judge rule added).
Fifty-seven are in `rocq/JitKRefBase.v` (branch `p2/kref-base`), KRef's structure: the JitKRef statements `VRel_down`,
`VRel_wext`, `ERel_down`, `KRef_scope`, `sealed_stable` and `storehas_stable`; monotonicity of SRel, KRel, ERel, EnvRel
and ObsT (two listed directions, SRel and ObsT up in wext, are false and refuted in Rocq: `SRel_wext_refuted`,
`ObsT_wext_refuted`); source anti-reduction with and without an IO prefix and in ERel form for let, if, cond, type, a named
call of a D function and lambda application; target-step reduction with a target resource step matched by the source's;
wrong-state matching; the bind lemma `ERel_push` and a KRel lemma for every frame kind, the application frames under
`AppRel`, which is a hypothesis there; and `world_closed`, world reachability for the `=` budget (S-local lok does not follow from SRel: `SRel_lok_refuted`). No compatibility lemma
and not the fundamental property, so `OB-JIT-LOWER-FRONT` stays open.
Fourteen are in `rocq/JitKRefCompatClo.v` (branch `p2/kref-clo`), the compatibility lemmas for closures and dynamic
application. `compat_lambda` and `compat_freeze` are the JitKRef statements, proved with no induction hypothesis: each
side allocates one cell, the world grows by the fresh pair (fresh by `world_closed`; `SRel_alloc`), `same_id` holds for
the new locations, and VBody's body clause follows from the body's KRef at every lower index. KRef relating only g is no
obstacle: the closure's identity key is related because the new pair is in every larger world. `compat_lambda_lt` and
`compat_freeze_lt` are the reflexive forms from `fund_below k`. `app_rel` proves `AppAll` at every index up to k from
`fund_below k` and `prim_compat_statement`, by induction on the index: closures use VBody's clause at the lower index
(the target's application step pays it), over-application the KApply frame, arity errors and non-callable heads (symbols,
data) raise alike, and a partial application calls through the function table, equal on both sides under SRel (an unbound
name raises `XUndefinedFun`; a user body is related by `fund_below`; a primitive by `prim_compat_statement`, eval-kl's
expression by `fund_below` in the empty environment). `compat_app_core` and `compat_app_lt` give EApp at index k; the
JitKRef statement is proved only as `compat_app_of_fund : fund_gen_statement -> prim_compat_statement -> compat_app_statement`,
because a stored function or primitive runs code outside the expression. Mutant `ShenJitKRefLamNoSameId` (VBody's VLam
clause without `same_id`) is rejected, first by `VBody_ground` in `rocq/JitKRefGround.v`.
Sixteen are in `rocq/JitKRefPrim.v` (branch `p2/kref-prim`): `prim_compat`, the JitKRef statement
`prim_compat_statement` with no hypothesis, from one lemma per primitive family (arithmetic and conversions; lists,
strings and symbols; vectors, where absvector extends the world; globals; IO; errors; `=`; eval-kl's parse step,
`parse_sk`), `prim_compat_table` for the table, and `port_compat_of` / `port_param_jit` for port primitives (vacuous for
`jit_rules`, which gives none). The `=` case (`prim_param_eq_from`, instantiated with `JitEqBudgetCore.eq_budget_closed`)
moves each side's budget to `S (length w)` over the world's side of the heap, then walks both sides in lockstep
(`eq_lock`); it uses neither `eq_budget_statement` nor any lok. Mutants `ShenJitKRefAbsvectorNoWext` and
`ShenJitKRefEqBudgetFree` are rejected. With `prim_compat` proved, `compat_app_of_fund` needs only `fund_gen_statement`
(not combined into a new audited statement); the fundamental property is still unproved (`compat_call` is in `JitKRefCompatCall.v`; the control
compatibility lemmas and `compat_defun` are in `JitKRefCompatCtl.v`, above).
Five are in `rocq/JitEqBudget.v`: the old `=` budget statement refuted, `=` on jit numbers a partial equivalence, and
the budget lemma reduced to one cell step, whose core is proved in `JitEqBudgetCore.v` (below).
Thirteen are in `rocq/JitEqBudgetStep.v`: the step of the core's induction on a closed set of cells, under S-relativized
hypotheses only (`closed_in`, `lok_in`; no global lok). For the least-budget true pair x, y: their pointers are identical and
their other leaves agree (`least_true_pointers`; the `ShenJitEqStepNotLeast` mutant, without the least premise, is rejected), the
surgery redirecting y to x keeps the rest closed (`closed_after`), it simulates at the same budget (`same_budget_sim`) and back
with one more (`shifted_sim`), and `step_settled` carries settledness from S minus y at n to S at n + 1. The base case is proved
in `JitEqBudgetWalk.v` (below) and the assembly in `JitEqBudgetCore.v`.
Eight are in `rocq/JitEqBudgetWalk.v`, the core's base case (branch `p2/eq-walk`): for a set S of cells closed under the
pointers in their data, with no two distinct cells ever comparing true, a cell comparison that answers at some budget
answers the same at budget |S| - 1 (`walk_bound_pred`, and `walk_bound` at |S|). It needs only that number equality is
symmetric and transitive, and no lok hypothesis. `walk_bound_needs_trans` refutes it without transitivity (the
tolerance profile on h5). The step case is the `JitEqBudgetStep.v` work above.
Proof mutants `ShenJitWalkNoTrans`, `ShenJitWalkTolInstance` and `ShenJitWalkPrefixAbove` are rejected.
Three are in `rocq/JitEqBudgetCore.v`, the assembly (branch `p2/eq-assembly`), which discharges `OB-JIT-EQ-BUDGET-CORE`:
`eq_budget_closed` says that for number equality symmetric and transitive, a heap h and a NoDup set S of allocated cells
closed under the pointers in their data, = on two operands whose pointers lie in S answers at every budget >= |S| + 1 what it
answers at |S| + 1 (no lok hypothesis, global or S-local; induction on |S| with the step and `walk_bound`, and a case split
on the decidable goal, so no excluded middle). `eq_core` is `eq_core_statement (jit_rules sealed)`, with S all cells, and
`eq_budget` is `JitLowerEquiv.eq_budget_statement sealed`, through `eq_budget_from_core`. Proof mutants `ShenJitEqCoreNoTrans`
and `ShenJitEqCoreNoClosure` are rejected.
Twelve are in `rocq/JitFrontD.v` (D00, branch `p2/D00`, merged by `p2/r1-d00-merge`): the store D of the front rules is a lowered store, each
callee's erased stage 0 normal form, because Com's FunRel makes a store body the one its code lowers. Proved:
`D_compiled'_spec` and `D_compiled'_D_compiled` (the per-callee emit check), `D_of_nodup` and `D_of_wf` (D built in
Rocq from decoded stage 0 data is well formed), and `D_cons_prim_of_Com`. Stated, not proved: `aeq_sound_statement`,
`inline_site_sound_statement` (the inline rule's fact: alpha-equivalence, integer substitution, thaw-with, depth cut)
and `bind_site_sound_statement`. Proved by r1-d00-merge: `Comp_sfx`, `ops_safe_lit`, `prim_gate_ok`, `cblk_of_Comp` (a JitLowerRel.Comp derivation has no blocker: no special form, primitive outside `pmap`, `=` without a literal operand, or named call missing from the code), `cblk_CompFn`, `cblk_reject` and `D_why_spec`, so why `D_compiled'` fails is Rocq-derived: `thaw` needs apply (emit family App); `shen-jit.deref=`, `shen-jit.unify=`, `shen-jit.unify=!`, `shen.bind!`, `shen.bindv` and `shen.unwind` call port primitives with no approved source meaning (`OB-JIT-PORT-PRIMS`; identity, `OB-JIT-IDENTITY-MODEL`, for the port forms), a decision-gated named residual, besides Store/DoFold/App/Eq features. Test, not proof: `bind_site` accepts all 37 stage 0 bound-now sites (6 definitions) against their `D_of` store with X, Y and B from the source call; `inl_site` accepts all 5430 real inline sites (5360 alpha, 24 integer, 22 thaw-with, 18 depth cut, 6 only with fold), matching the Python census; `shen.bindv` and `shen.unwind` enter D as inline callees. Mutants `ShenJitFrontAlphaCapture`, `ShenJitFrontInlFrozenFree`, `ShenJitFrontDCompiled`, `ShenJitFrontPortUnify`, `ShenJitFrontInlHidden`, `ShenJitFrontBindLetdo` and, from r1-d00-merge, `ShenJitFrontCblkCondTrue`, `ShenJitFrontCblkEqAll`, `ShenJitFrontWhyOther`, `ShenJitFrontSiteNargsNoInfer`, `ShenJitFrontPairReadBack`, `ShenJitFrontIsitesNoLets` and `ShenJitFrontBindFresh` (bind_site without its `fresh_seq` guard; Example `site_bind_fresh` passes the outer `a1` as Y, which the expansion's own `a1` would capture) are rejected (each compiled in Rocq 9.3 against the lane build). Mutation pin 214 on the branch; merged onto `p2/int` after KTerm (`cd991df`), the union has 475 audited statements (463 + JitFrontD's 12) and mutation pin 216 (203 + the 13 Front mutants).
Forty are in `rocq/JitFrontSugar.v` (r1-f-sugar, branch `p2/r1-f-sugar` on `p2/int` 7cb676e): the norm checkers of the cond, sugar, thaw-sugar and trap-sugar families, each proved to establish KRef from the source to its rewrite for any recursive checker that does (`chk_cond_sound`, `chk_sugar_sound`, `chk_thaw_sound`, `chk_trap_sound`), from the rule theorems `sugar_type`, `sugar_protect`, `sugar_lamapp`, `cond_true`, `cond_if`, `thaw_sugar` and `trap_sugar`; `chk_front` (congruence plus the four, by fuel) is proved sound under Section hypotheses naming the compatibility statements and then instantiated (`chk_front_sound`, premise `D_wf` only). fn sugar, eval-kl to `shen-jit.eval-kl`, curried dynamic application and multi-argument lambda application have no rule (argued unsound, not refuted in Rocq). Mutants `ShenJitFrontSugarCondTrueAny`, `ShenJitFrontSugarCondIfSwap`, `ShenJitFrontSugarProtectAny`, `ShenJitFrontSugarLamIdKey`, `ShenJitFrontSugarThawAny` and `ShenJitFrontSugarTrapScope` are rejected (Rocq 9.3, against the branch's build). Test, not proof: on the decoded table `chk_front` accepts 418 of 955 norm links (source form against the erased `.norm` witness), including all 390 whose fired families are within these four. The branch has 515 audited statements and mutation pin 222. No validated count changes.
Eight are in `rocq/JitFrontProlog.v` (r1-f-prolog, branch `p2/r1-f-prolog`): norm's bound-now rule `bind_rule` is proved sound for every store D from `D_wf` (`bind_rule_sound`; with `beq_sound`, `ERel_letdo`, `KRel_do_tail`, `KRel_ca_let`, `KRel_ca_last`), and D00's `bind_site_sound_statement` is refuted in Rocq (`bind_site_unsound`, with `star_reach`): bind_site does not guard the thawed body against KLPort's `id_key`, which the source's freeze closure binds to its own cell. Test, not proof (Rocq `prolog_scan` over the 955 parsed stage 0 sources): cut-fail's and deref='s source shapes occur in 0 definitions; bound-now's direct shape in 6 (25 sites), unified-now's in 4 (7). Residuals with ledger entries: `OB-JIT-FRONT-PROLOG-UNIFY` and `OB-JIT-FRONT-PROLOG-DEREFEQ` (decision-gated: identity and port primitives), `OB-JIT-FRONT-PROLOG-CUTFAIL` (no rule; vacuous for stage 0). Seven proof mutants (`ShenJitFrontProlog*`) rejected; audit 483 statements, mutation pin 223 on the branch. The full-pipeline validated count is UNKNOWN.
Merged into `p2/int` by merge-r1-f-prolog (p2/r1-f-prolog 675aa35 after r1-f-sugar 5a478a7): the union has 523 audited statements (515 + the 8 of JitFrontProlog) and mutation pin 229 (222 + the 7 `ShenJitFrontProlog*` mutants); no statement changed. The source judge accepts 148 of 955; the full-pipeline validated count is UNKNOWN.
r21-emit-spec-land, on branch `p2/r21-emit-spec-land` (its merge into `p2/int` is the integrator's and is not recorded here; this entry describes the branch). Commit `52f913c` is a `--no-ff` merge of `p2/r1-emit-spec-merge` `7bb9bb7` onto `p2/int` `f42d6c4`, not a linear rebase: every `rocq/JitEmit*.v` is byte-identical to `7bb9bb7`, no other Rocq file changes against `f42d6c4`, and `call_preservation_src_statement` (moved from `JitLowerEquiv.v` to `JitKRef.v` by K00, alias kept) is byte-identical to `4a7346e`. At `52f913c` the union had 700 audited statements (523 + the branch's 161 + 16 proved emit lemmas the audit had left out) and mutation pin 266 (229 + 37 `ShenJitEmit*` mutants). A later commit merges `p2/int` `da4b545` (r21-image-lane, +4 statements, +1 mutant) into the branch: 704 audited statements and pin 267 (230 + 37; arithmetic, `make report` not rerun). `scripts/check-shen-jit.sh` gains a syntactic gate (exit 14 since the `da4b545` merge, whose image step uses 13): outside its own `rocq/JitEmitRule<X>.v` no file uses a Rule_X hook's generated schemes or constructors, names a hook in a proof script, matches an empty hook, or uses the nested Comp block's generated schemes instead of `Comp_ind'` (a grep, test evidence: six planted violations each fired, the copy inside the lane exited 13; it cannot see a destruct of an unnamed Comp hypothesis. A hand audit covered the JitEmitInv and JitEmitKont lemmas with a Comp, CompT or CompOp premise in their statement and every inversion site there: none eliminates such a hypothesis, and the Sim*_of_sim' destructs are of CompOps, CompW and CompTA, which have no hooks. Comp hypotheses reached by destructing MS', EvalCtx or KC' were not audited). Lane on `52f913c` (superseded as evidence for the branch head by the run on the merge commit, below) (SKIP_DIFF=1, under rocq-slot, Rocq 9.3): exit 0, 700 of 700 Closed under the global context, rocqchk passed, stage 0 148 accepted of 955 as recorded, differential NOT RUN; log sha256 `3d122958a14ede4994ebabc1e5c0014e14be0362730d232eeff3a3ed90d3972b`. Mutants: all 115 of `tests/mutate-shen-jit.py` (37 `ShenJitEmit*`, 78 others) refused by Rocq 9.3 (the failing lemma is recorded per mutant; 36 of the 37 emit mutants fail in the lemma their description names, `ShenJitEmitCatchUpNone` failed earlier, in `cx_src_catch_up`'s proof script, before `cx_ms2`; the mutant now also re-proves `cx_src_catch_up` by `SS_refl`, so it fails in `cx_ms2`); log sha256 `05f2102be507485f1557b3dfa3e311b79620b0a17e9d86c2fa5fba09d5ecbe8d`. The back-end statements stay stated, NOT proved: `sim_X_statement` for the seven families, `sim'_statement`, `preservation'_statement`, `call_preservation'_statement`, `call_preservation_src'_statement`, `old_reflect'_statement` and `old_reflect_core_statement` (truth UNKNOWN); `old_reflect_statement` and `preservation_noenv_statement` are refuted at a named instance (`old_reflect_false`, `env_ok_needed`). Run on the merge commit: the branch head with code, `b02db36` (tree `0669447601159af3e5e23162c817fd9ddd1e796c` by `git rev-parse b02db36^{tree}`; `fc0a9fd` merges `p2/int` `da4b545`, and `b02db36` exempts JitEmitNestTest's self-contained `JitEmitRelDummy` block from the term-level gate as JitEmitRel's own block is). Lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-emit-spec-land-b02db36-lane /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` on a `git archive` of `b02db36`, Rocq 9.3, 16:43:11Z to 17:13:56Z, LANE_RC=0: emit syntactic gate 0 violations, 704 of 704 Closed under the global context (Audit_Jit.log has no other line), rocqchk passed, emit term-level gate 0 violations over 285 printed constants of 4 modules, stage 0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN; log sha256 `5366da18bad3857e9348066ef71a588c79469485ebdd258dd69efaade8dba6ac`. Mutants: all 116 of `tests/mutate-shen-jit.py` (37 `ShenJitEmit*`, 79 others: the 78 of `f42d6c4` plus `ShenJitImageNoCodeEq`) refused by Rocq 9.3 (`rocq-slot timeout 3600 rocq compile`, -P2), 0 accepted, 0 timeouts; `ShenJitEmitCatchUpNone` now fails inside `cx_ms2` (line 1426 of the mutant, `cx_ms2` starts at 1419); log sha256 `09b699826026939e2c94c51b13ae5cb512119b582d1e17d5dc633d0f31b88d9b`. Term-level gate plant (test evidence, not proof): the verifier's plant, `destruct H; easy` on a `JitEmitRel.Comp` hypothesis added to `JitEmitKont.v` and compiled with `JitEmitInv.v` into a scratch copy of the build, makes the gate exit 1 with 7 violations (`plant_kont`, one per hook constructor branch); output sha256 `1c07d346b622aaae66fcb1e95674529e9db2813ccfe8bf69cf249069cc5203c5`. Planted direct matches on `Rule_Eq` (destruct, inversion) and `easy` through `Rule_Eq_ind` also fire. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), the differential, the full-pipeline judge (so the count of kernel definitions validated out of 955 is UNKNOWN), `gate_tests.sh`, `check-shen-jit-norm.sh`, `make report` (pin 267 is arithmetic). Lane rerun on the head `38d321d` (docs and ledger only over `b02db36`; `git diff --quiet b02db36 38d321d -- rocq scripts tests` is empty, so the 116-mutant log `09b69982...` applies to the head's proof tree): `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-emit-spec-land-38d321d-lane /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` on a `git archive` of `38d321d`, Rocq 9.3, 18:09:35Z to 18:37:30Z, LANE_RC=0: emit syntactic gate 0 violations, 704 of 704 Closed under the global context, rocqchk passed, emit term-level gate 0 violations over 285 constants of 4 modules, stage 0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN; log sha256 `4417b76110413d04721bc6657b81c7798e9974455834fff3aeb0365ed7cf1c8f`. An independent verifier run on `38d321d` (the verifier's, not this branch's) also had LANE_RC=0, log sha256 `5383dc4d389e817e4f8201000d629d98796c78fd920e58e0a2480d9cc824eb51`. Gate scope: while every Rule_X hook is empty (`Inductive Rule_Eq ... := .` and so on), the syntactic gate's constructor-match check reports "0 hook constructors" and checks nothing; the term-level gate is the operative non-inversion check at this stage, and the constructor check becomes live when a family adds constructors (the planted destruct and inversion of `Rule_Eq` fire even on the empty hook). Merge, not rebase: `p2/r1-emit-spec-merge` itself contains five merges of `p2/int`, and `52f913c`, `fc0a9fd` and `b02db36` are cited evidence anchors that a squash would orphan; the head is a fast-forward from `p2/int` `da4b545`. The merge into `p2/int` is the integrator's and is not recorded here.
r22-int-land (integration, branch `p2/r22-int-land`, to be fast-forwarded into `p2/int`): `p2/int` `da4b545` fast-forwarded to `p2/r21-emit-spec-land` `8326f65`, then `p2/r21-mutation-hygiene` `903698c` merged as `72bf05f`. Shared registries resolved by union: `rocq/modules.d/70-jit.list`, `rocq/Audit_Jit.v` (708 statements: 704 + the 4 of `JitKRefCallNoTableCex`), `rocq/audit.d/Audit_Jit.count` 708, `tests/mutate-shen-jit.py` (117 Shen/JIT mutants), the `scripts/report.py` pin 268 (267 + `ShenJitKRefCallNoTableCexTable`; computed, `make report` not run), the `scripts/check-shen-jit.sh` FILES list. `p2/r1-emit-spec-merge` `7bb9bb7` is an ancestor through `8326f65` and is merged once (`52f913c`). No `*_statement` definition changed against either parent, and every `*_statement` of `4a7346e` is present with the same text (whitespace-normalized), `call_preservation_src_statement` included. Evidence on the proof tree of `72bf05f` (this docs-only commit changes no file under `rocq`, `scripts` or `tests`), in buri-lps, Rocq 9.3, from a `git archive` of `72bf05f` in `/work/p2-r22-int-land`:
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-int-land-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 18:43:50Z to 19:13:29Z, LANE_RC=0: emit syntactic gate 0 violations (0 hook constructors, so its constructor check is vacuous while the hooks are empty), 708 of 708 Closed under the global context, rocqchk passed, emit term-level gate 0 violations over 285 constants of 4 modules, stage 0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded, image step as recorded, differential NOT RUN; log sha256 `37d18d8dead7e3f1b4413ae16bfad26aa781170d1ffa3cbd4583515abecf7516`.
- audit: `Audit_Jit.log` (sha256 `3b262a4f07f4b26131e8364d35f1c8fb7fbfc50b72b229df06ae09862a1e52bf`) has 708 lines "Closed under the global context" and no other output, one per `Print Assumptions` of `rocq/Audit_Jit.v`, so each DoD (1) theorem listed there is closed: `JitKRefFund.fundamental` (`fundamental_statement`, EnvRelAll form), `JitKRefFund.KRef_refl` (scoped), the 14 `compat_*` (`lambda`, `freeze` in JitKRefCompatClo; `lit`, `var`, `let`, `if`, `and`, `or`, `cond`, `type`, `defun` in JitKRefCompatCtl; `trap`, `app`, `call` in JitKRefFund), `JitKRefBase.VRel_down`, `VRel_wext`, `ERel_down`, `sealed_stable`, `storehas_stable`, `JitKRefFund.store_refl`, `adequacy`, `call_preservation_src`, `JitEqBudget.jit_eq_per`, `JitEqBudgetCore.eq_core`, `eq_budget`, `eq_budget_closed`.
- mutants: `python3 tests/mutate-shen-jit.py` (117 names), each compiled by `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-r22-int-land-out Buri <name>.v` two at a time, 19:13:38Z to 19:37:29Z: 117 of 117 rejected with an `Error`, 0 accepted, 0 timeouts, 0 resource failures; log sha256 `591d0e3f02a792806c94d78c949e7fff6f5de850e8f9d83288c507262f37c9f7`.
Counts: 148 of 955 (source judge); full-pipeline validated: UNKNOWN. `make prove`, `make report`, the differential and the gate tests were not run here: UNKNOWN.
r22-image-verdict (branch `p2/r22-image-verdict` on `p2/int` `fe461f4`; the image track's scoped outcome, DoD (5)): `OB-JIT-IMAGE` stays partial, scoped into CODE, INIT, SEALING, READER and FILE, each with a verdict tied to a command and log sha256 in [SHEN-JIT-IMAGE.md](SHEN-JIT-IMAGE.md). New: the sealing exclusion is the Rocq definition `JitImage.JitImageSealing.sealing_exclusion_statement` (no configuration the source run reaches evaluates a `defun` of one of the 65 extension names), with its name list `JitImageSealing.ext_names`; both in `Audit_Jit` (710 statements), closed as definitions. It is a premise: nothing proves it, the top theorem does not take it yet, and `OB-JIT-IMAGE-SEALING` stays open. The image census (`image_facts`, pinned in `tests/shen-jit/image-facts.txt`) gained four fields, so the 18-versus-24 gap is lane-pinned Rocq census: 65 definitions unsealed, their names exactly the premise's list (`cn_ext_names_ok`), 115 sealed sites in 45 definitions; a census mutant dropping one name is rejected by the lane's diff. `image_code_ok` is unchanged and still closed.
- lane: `cd /work/p2-r22-image-verdict && SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-image-verdict-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` on `aa1a7e5` (git archive), 21:19:36Z to 22:06:39Z, LANE_RC=0, log `/tmp/p2-r22-image-verdict-lane.log` sha256 `80e439169544b626f15d69f048907beacab49cd30271d6aec50455ecf74508fd`: 710 audited statements closed, rocqchk passed; stage0 148 accepted of 955 as recorded; image: `image_code_ok` and `image_mutants_caught` closed, census as recorded (`s0/image-facts.txt` sha256 `04fd3ee3775b9c04ebcf5e67c26107f85d304af76e277edfd95f590137431db8`, equal to the pin); `Audit_Jit.log` sha256 `2d61479f7c55b04993647d04e84200deed500458606184067db4cefe0cc6800d`; differential NOT RUN
- measurements: `bash spikes/image-decode/meas.sh` at `aa1a7e5`, rc 0, log sha256 `01ac4f10e259857d7568c4e0eac73667eab8716db95114bb51b8f4428af2a2d6`, every output hash identical to r21-image-lane's.
Counts: 148 of 955 (source judge); full-pipeline validated: UNKNOWN. `make prove`, `make report`, the differential, the gate tests and the full mutation suite were not run here: UNKNOWN. No proof mutant was added (the new Rocq items are definitions), so the mutation pin stays 268.
r22-t02-refresh (branch `p2/r22-t02-refresh` on `p2/int` `fe461f4`; census only, no Rocq file changed): the feature census is refreshed against the source judge's 148 and gains a per-family forecast, `spikes/pass-split/FORECAST.tsv` (sha256 `ef8cce15...`), for the family tasks' count floor: per norm and emit family, the definitions forecast accepted under the merged features plus that family. It is census evidence, not proof and not a validated count. `feature_census.py --accepted` and `--check-tsv` check the current-set prediction against `tests/shen-jit/stage0-accepted.txt` (0 mismatches; a perturbed pin is rejected). No theorem, checker or relation is added, so no audit count, mutant or pin changes. Counts: 148 of 955 (source judge); full-pipeline validated: UNKNOWN.
r21-base-land (integration, branch `p2/r21-base-land` on `p2/int` `91718d4`, then `ea7659b` merged): `--no-ff` merges of `p2/r22-make-prove-818` `e75c891` (`78270b1`, proof scripts only: `rocq/JitEqBudgetStep.v` `apply IH; assumption` for Coq 8.18) and `p2/r22-t02-refresh` `2d7a824` (`b314bc7`: `FORECAST.tsv`, `feature_census.py`, the `stage0-residuals.txt` header, FEATURES.md; the STATUS.md conflict kept both entries). No statement changed; audit count 710 and mutation pin 268 unchanged. Evidence on `b314bc7` (tree `5f2f9c7220f38d37ebb8ef31edfc95470ddec0de`, `git archive b314bc7 | shasum -a 256` gives `e4fbcfbabdfa5fe0bbaa5a697fd92ded2b18ea863fc4805d8684f3b530175873`, the sha256 of the tar the runs extracted; an earlier version of this entry gave `20393c61...`, which no command reproduces and is withdrawn):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-base-land-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` in buri-lps (aarch64, Rocq 9.3), 01:05:45Z to 01:59:19Z, LANE_RC=0, log sha256 `b9c068c7b5017e2d0ce6a965bb4d56ec4274e00d6f9d5fb8bbf0347f64547cba`: 710 audited statements, `Audit_Jit.log` 710 lines all "Closed under the global context" (sha256 `2d61479f7c55b04993647d04e84200deed500458606184067db4cefe0cc6800d`), rocqchk passed, emit gates 0 violations, stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN.
- Shen/JIT mutants under Rocq 9.3: the 117 names of `python3 tests/mutate-shen-jit.py`, each `rocq-slot timeout 2400 rocq compile -Q /tmp/p2-r21-base-land-out Buri`, two at a time, 01:59:48Z to 02:29:41Z: 117 rejected with an `Error`, 0 accepted, 0 timeouts, 0 resource failures; log sha256 `53686993e0c94c0024b57f3b1406a691060030e9d0a5b8438168cc70b5a5c71a`.
- Coq 8.18 environment: a container `buri-p2-r21-base-land` from `ubuntu@sha256:78d4744ead1f5b19b04d0df558ab182a5300903900755e515b2ca4d10eb2044d` run with `--platform linux/amd64 --cpus 2 --memory 5g` under Docker Desktop 29.8.2 on the aarch64 host (amd64 user-mode emulation; the emulator kind was not determined), apt packages curl, ca-certificates, python3, make, git, libgmp10, xz-utils. `make bootstrap` (rc 0, log sha256 `e71c48c0bd6c1ef693b59fdbb156b06a6296f644af368c60414d0d02bfaeb6f9`) re-verified the cached host archive and the Coq debs against their pinned sha256 (`scripts/bootstrap`, `rocq-packages.lock`) and extracted them: Coq 8.18.0, OCaml 4.14.1. The emulated job held one buri-lps rocq-slot throughout.
- `make report` (whose `make check` runs `make test`, `make prove`, `make conformance` in that order) in that container on the same tree, budget `timeout 43200`, 01:06:19Z to 05:33:59Z, rc 0, log sha256 `09d47b1b7622eeab5aca76ec53084d44ec536d9b137ef2f9140ff5e415f79159`. So `make prove` under Coq 8.18 exited 0 as a prerequisite of `make check` (not run standalone): `_build/prove.log` sha256 `a5ddc9e0b17ea20adb95d007f6b2fbccc9eb4e6e557897037b779fc29a639b82` ends `BURI_ROCQ_OK 1671 audited theorems; 18 equation bridges; 12 native compiler schemas; raw capture validated; coqchk replay passed` (1671 = the sum of `rocq/audit.d/*.count`), and `scripts/proof-mutations` (the full mutation suite) printed 268 `Rejected proof mutation:` lines, 117 of them `ShenJit*`. `_build/check.log` sha256 `f2959d3f60b9e937bd94a02f541dd5b14e4a18d296c2b2fc2c40ae462d5e16a4` has `BURI_GATE_TESTS_OK 27` and the 27 suite lines; `report.py after` passed, so the measured mutation count equals the `scripts/report.py` pin 268; `_build/report.json` sha256 `6cdef54ce3d7554084cc1a9d6a5c0785d5dd4defd851e5701541a653f2a374c7`. Coq 8.18's `Audit_Jit.log` has the same sha256 as the lane's under Rocq 9.3.
- census (not proof): `python3 tests/shen-jit/feature_census.py --check-tsv spikes/pass-split/features.tsv tests/shen-jit/stage0-accepted.txt` on the tree, rc 0, "rocq_src accepted 148, predicted 148; pinned 148; mismatches 0", log sha256 `d383f8797c5d56559bd6eb39d8a8ad842bec51bc18d91868cfa0c33bf113ec24`; `feature_census.py` sha256 `b4eb11f4...` as r22-t02-refresh recorded.
Counts: 148 of 955 (source judge); full-pipeline validated: UNKNOWN. Not run here, UNKNOWN: the differential (lane without SKIP_DIFF), the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`.
Head update: `ca87436` merges `p2/int` `ea7659b` (r21-decision-intake: `docs/decisions/p2-decisions.md` and `spec/obligations.json` only) with `--no-ff`; `5fee5c5` (docs only) updates README's last-full-check section and gate table to the `make report` results above (1,671 audited theorems, 268 rejected proof mutations, 1,126 checks across 27 suites, 108 conformance cases, 27 orchestration checks) and corrects the `git archive` sha256 above. `git diff --quiet b314bc7 5fee5c5 -- rocq scripts tests spikes Makefile` is empty, so the 117-mutant run and `make report` above apply to `5fee5c5`'s proof tree by that identity (they were not rerun on `5fee5c5`). Lane rerun on `5fee5c5` (`git archive 5fee5c5 | shasum -a 256` = `b74f6516f42c65ee800d6d71bad6d755a3a422df07494f177d4064ab545c8373`, extracted in buri-lps `/work/p2-r21-base-land`): `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-base-land-out timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, Rocq 9.3, 06:11:28Z to 06:43:48Z, LANE_RC=0, log sha256 `b9c068c7b5017e2d0ce6a965bb4d56ec4274e00d6f9d5fb8bbf0347f64547cba` (identical to the `b314bc7` run): emit gates 0 violations, `Audit_Jit.log` 710 lines all "Closed under the global context" (sha256 `2d61479f...`), rocqchk passed, stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN. Commits after `5fee5c5` on this branch change only docs. Not run on `5fee5c5`, UNKNOWN: the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`, the mutants and `make report` (bound by tree identity only).
r21-front-land (integration, branch `p2/r21-front-land` on `p2/int` `61f59e5`): `--no-ff` merges of `p2/r1-share-ht` `0695f04` (`4efdbbd`), `p2/r1-f-inline` `be367ab` (`56bb04d`) and `p2/r1-f-copy-fold-apply` `6278940` (`9106846`). No statement changed: the five front files (`JitFrontShare.v`, `JitFrontCheck.v`, `JitFrontChainTest.v`, `JitFrontInline.v`, `JitFrontCopyFold.v`) are byte-identical to their branch heads, and `git diff --quiet 61f59e5 9106846 -- rocq` excluding those files and the registries is empty. Registries unioned append-only: 821 audited statements (710 + 68 + 16 + 27; every audit line of `p2/int` and of each branch head present, none duplicated), mutation pin 290 (268 + 6 + 5 + 11, arithmetic), 139 Shen/JIT mutants, `70-jit.list` and the lane's FILES gain the five modules, `stage0_to_rocq.py` gains `--share` (share-ht's `DEEP_MODES` dispatch for `--norm` and `--share`, merged as is) and `--uncurry`. Refutations kept, each audited: `JitFrontInline.inline_site_unsound` and `bind_site_unsound`, `JitFrontProlog.bind_site_unsound`, `uncurry_not_kref`, `fold_arith_needs_store`, and the HT/HP counterexamples `share_needs_thaw_outright`, `lit_kref`, `ht_not_com`, `ht_not_compiled`, `share_needs_hd_tl`. Superseded, recorded in the ledger under `OB-JIT-LOWER-FRONT`: `p2/F00` (`dd6d791`) is an ancestor of `p2/r1-share-ht` and lands through it; 14 of its `JitFrontShare.v` statements were replaced there (reuse in the rule, FrontHyps derived, HP added, `share_needs_hd_tl` showing HP necessary). `p2/D00` (`d9b7cff`) entered `p2/int` squashed by `p2/r1-d00-merge` `3338413`: all 145 of its declarations are in `p2/int` with the same statement text, and only stale comments differ, so it is not merged. The README obligations row is left as on `p2/int` (a snapshot as of `1495f49`; share-ht's edit of it is dropped); the ledger now has 214 obligations. Decision items 5, 6 and 8 stay open. Evidence on the proof tree of 9106846 (git archive 9106846 | shasum -a 256 = 4bd0dee6884d49f47973e2403c4c14b32e943b384f5c767c526694ef085bbbbe, extracted in buri-lps /work/p2-r21-front-land; later commits on the branch change only docs and the ledger): lane `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-front-land-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, Rocq 9.3, 07:59:56Z to 08:39:28Z, LANE_RC=0, log sha256 bc9986ead6d7ca81355f05cb19a5c8491c61be6e85f1402af4ce849be6f5c83c: emit syntactic gate 0 violations, Audit_Jit.log 821 lines all 'Closed under the global context' and no other line (sha256 51b8a2db046449e4baf54f8e89d0e7c42ab47edd3f4991ce71d652a60b947aa4), rocqchk passed, emit term-level gate 0 violations over 285 constants of 4 modules, stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN. Mutants: all 139 names of `python3 tests/mutate-shen-jit.py` (48 ShenJitFront*, the 22 new ones included), each `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-r21-front-land-out Buri <mutant>.v`, two at a time, 08:42Z to 09:28Z: 139 rejected with an Error, 0 accepted, 0 timeouts (results sha256 b31f3e8becff68812b5782736211d1825732231259c99178dd2c54b51d17f948, per-mutant error line and message sha256 1eb7ecc08e2047fc9db63d4bfcb639d75294ded377ff8e35f5d71f0070db6a74). Controls in the same -Q build: the unmutated JitFrontCheck, JitFrontChainTest, JitFrontShare, JitFrontInline and JitFrontCopyFold under fresh names, and the unmutated JitFrontD + JitFrontInline chain, each compile with rc 0. Counts: 148 of 955 (source judge); full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: make prove (Coq 8.18), make report (pin 290 is arithmetic), the differential, the full-pipeline judge, check-shen-jit-norm.sh, gate_tests.sh.
Sixty-five are the front checkers (branch `p2/F00`, merged onto `p2/int` with share's reuse on branch `p2/r1-share-ht`).
Six in `rocq/JitFrontCheck.v`: `fchk`, one checker for every front pass, parameterised by rewrite rules (equality with
`scoped`, the same head with recursion, then each rule given the checker at one fuel less), `fchk_sound` from a
`FrontHyps` premise and each rule's `rule_sound`, and `fchk_rejects_unscoped` (vm_compute). Eight in
`rocq/JitFrontChainTest.v`, a synthetic test: two toy source rewrites chain at one node (vm_compute). Fifty-one in
`rocq/JitFrontShare.v`. `front_hyps` derives FrontHyps from D_wf, every other field a closed theorem of the KRef track,
so FrontHyps is no longer a premise anywhere. Share's else rewrite, (if C X Y) to (let ElseN (freeze Y') (unchain C X'
ElseN)), and its reuse of a chain variable for a hd/tl the chain took (lower.shen's reuse/canon) are one rule: the
chain records path facts for its lets of (hd y)/(tl y) (`chain_fact`), and the then branch is checked by `then_chk`
(rec, a source path against a target variable with the same fact over a scope variable, or the same named call or
let). `check_share_sound` is closed with three explicit premises: HT (D defines thaw as the kernel does), HP (D holds
hd and tl as the primitives, added by this task, each half necessary by `share_needs_hd_tl`, a closed Rocq counterexample; `hp_of_com`: any store with Com meets its
store side, but D_wf then needs hd and tl in the image's sealed list, not established) and D_wf. HT cannot be dropped:
`share_needs_thaw_outright` gives a D (hd and tl only) where D_wf, FrontHyps and HP hold and share_rule is not
rule_sound (the target's `(thaw G)` raises XUndefinedFun where the source returns). HT is not discharged for the
pinned D, and on this back end cannot be: thaw's function can only be the initial store's (`thaw_stable`,
`thaw_defun_refused`: defun refuses thaw, the kernel's own defun included), and Comp has no dynamic apply
(`comp_no_app`), so no store meeting a D with thaw has Com (`ht_not_com`) and D_compiled fails (`ht_not_compiled`):
the share link cannot yet be composed with call_preservation_src. Named residual `OB-JIT-SHARE-THAW` (HT, and HP's
sealed side), awaiting the lead's and Reuben's decision (no report to Reuben is evidenced by this task).
HT, HP and D_wf hold together at a model D (`share_premises_sat`), so check_share_sound is not vacuous; whether they
hold for the pinned D and sealed is UNKNOWN. **Share link at v0.6: 4 of 4 share rewrites validated** (`share_rewrites_validated`, vm_compute, in
the lane: `shen.macros`, `shen.process-let`, `shen.lambda-of-defun`, `shen.process-assoc`), and a report-only run of
check_share on all 955 pairs of the witness set (sha256 `6881eb29...`) accepts 955 of 955 (951 unchanged by share).
These are share-link counts, not the full-pipeline count. Mutants `ShenJitFrontNoScope`, `ShenJitFrontSameFuel`,
`ShenJitFrontShareElseSwap`, `ShenJitFrontShareThawAny`, `ShenJitFrontShareReuseOpBlind` (path comparison ignores
hd/tl) and `ShenJitFrontShareChainFactUnchecked` (chain fact without checking the target's let) are rejected, five at
decision lemmas or the Fixpoint guard and the last at `chain_fact_cases`'s proof (a proof-level mutant: with
rec = fchk share_rules it changes no decision) (Rocq 9.3; the Coq 8.18 compile of
these files, and so `make prove`, was not run).
r1-f-inline (`rocq/JitFrontInline.v`, branch `p2/r1-f-inline`, 11 November 2026). Proved: `aeq_sound` (`JitFrontD.aeq_sound_statement` for every sealed and D: alpha-equivalent expressions refine each other), first under Section hypotheses naming `fund_below` at every index and `prim_compat_statement` (`aeq_sound_of`), then instantiated with `JitKRefFund.fund_step` and `JitKRefPrim.prim_compat`; it runs on the ERel compat cores (which take different binders on the two sides), with an environment relation through the renaming (`REnv`; `REnv_tag` is where `binder_ok` keeps the closure identity key out of the renaming). REFUTED, with Rocq-checked counterexamples: `inline_site_unsound` (`~ inline_site_sound_statement`) and `bind_site_unsound` (`~ bind_site_sound_statement`). A frozen argument thawed in place runs on the source side inside the frozen closure, whose environment binds `KLPort.id_key` to the closure's new cell, and on the target side in the caller's environment; neither `frozen_free`, `hidden` nor bind_site's disjointness guard excludes `id_key`, so `(freeze id_key)` is accepted and the target raises `XUnboundVar id_key` where no source run does (`no_reach_iter`: a deterministic-chain invariant over `step_r`, whose only nondeterminism is the resource step to `XUser _`). Proposed fix, not applied (`JitFrontD.v` is D00's): reject a frozen argument with `id_key` free; `inl_site_g` and `bind_site_g` are the guarded checkers, their soundness NOT proved. Test, not proof (Rocq vm_compute of `site_report` on the decoded stage 0 table, stage0 set ec9b3872..., witness set e45add98...): 5430 inline sites, all read back, 5424 accepted with fold off and 5430 with fold on, the same with and without the guard; 0 sites with a frozen argument reading `id_key`; 37 bound-now sites, 37 accepted with and without the guard; JitFrontD's `inl_report` reproduces 5360 / 24 / 22 / 18 / 6. Mutants `ShenJitFrontAeqLamNoRn` (JitFrontD's Example `aeq_shadow` fails first; JitFrontInline's `aeq_lam_cx` pins the unsound direction), `ShenJitFrontAeqLetIdKey` (Example `aeq_let_cx` fails: the mutant accepts a pair `aeq_let_cx_not_KRef` proves is not a refinement), `ShenJitFrontInlGuard` and `ShenJitFrontBindGuard` (`inl_site_g_cx`, `bind_site_g_cx` fail: the mutant accepts the site `cx_not_KRef` / `bx_not_KRef` proves is not a refinement; test evidence about the guard, its soundness being open) and `ShenJitFrontChainFinalThrow` (`chain_ok` without its last not-a-raise check; Lemma `chain_final_raise` fails, and `no_reach_iter` would be false) are rejected. Revision after review: the earlier `ShenJitFrontChainNoThrow` (dropping the check on the configurations before the last) was an equivalent mutant, killed only by a proof script's shape (with no trap frame a raise propagates to the last configuration), and is replaced; `ShenJitFrontAeqLetIdKey` was likewise killed by script shape before `aeq_let_cx` existed. 539 audited statements after merging p2/int f42d6c4 (523 + 16), mutation pin 234 (229 + 5); `JitFrontInline.bind_site_unsound` is a second, independent witness of the refutation `JitFrontProlog.bind_site_unsound` also proves. Source judge 148 of 955 (unchanged); full-pipeline validated count UNKNOWN (no full-pipeline judge).
Twenty-seven are in `rocq/JitFrontCopyFold.v` (r1-f-copy-fold-apply, branch `p2/r1-f-copy-fold-apply` off `p2/int`
7cb676e, with p2/int f42d6c4 merged in for JitFrontProlog): the checker `cf_chk` (congruence plus fold-arith) and
`cf_chk_sound`, proved under Section hypotheses naming the `compat_*` statements (`cf_chk_sound_hyp`) and then
instantiated, `D_wf` its only premise; `cfold_run`, `ERel_src_ret` and `fold_arith_kref` (+ and - of integer literals
against the folded literal, with `+`/`-` bound to the primitive in D and every intermediate in range);
`fold_arith_needs_store`, a counterexample showing that store fact is necessary (a store SRel allows binds `+` to a user
function), so no D built by `D_of` (which never holds `+` or `-`) lets fold-arith accept a real site until D00's interface
item 2 is settled; `fold_cons_erase` (fold-cons is the identity at KLambda); `uncurry_not_kref`, a counterexample:
dynamic-application uncurrying is not in KRef (a partial-application head returns in the source and raises XArity in the
curried witness), recorded as decision item `OB-JIT-FRONT-UNCURRY`; `uncurry_scan` (a test: 0 dynamic applications of two
or more arguments in the 955 stage 0 sources, so the item changes no stage 0 verdict); and freeze and lambda copying
through the known-closure relation `KRefF` (`KRefF_nil`, `KRefF_let`, `KRefF_lam`, `KRefF_letfrz`, `KRefF_letlam`,
`ERel_thaw_site`, `KRefF_thaw`, `KRefF_thaw_call`, `apply_chain`, `lam_krel`, `ERel_lam_site`, `KRefF_lamsite`,
`cc_same_sound`, `cc_sound_hyp`, `cc_sound`, `copy_chk_sound`), including bound-now under a known frozen closure
(`KRel_ca_lastvar`, `KRefF_bindsite`, `cc_bind_sound`, through JitFrontProlog's `beq_sound`). Not proved: frozen-late
hoist, and inline-frozen's site rule (F-inline's); every D holding `shen.bind!` fails `D_compiled'` today
(`OB-JIT-PORT-PRIMS`), so the let-frozen-copy definitions stay full-pipeline residuals. `cc` has not been run over whole
stage 0 definitions. Mutants `ShenJitFrontFoldNoRange`, `ShenJitFrontFoldNoPrim`, `ShenJitFrontFoldMinusAdds`,
`ShenJitFrontCfVarScope`, `ShenJitFrontCopyLetScope`, `ShenJitFrontCopyNoDrop`, `ShenJitFrontLamArgScope`,
`ShenJitFrontKcInvIdKey`, `ShenJitFrontThawNoD`, `ShenJitFrontCopyBindScope` and `ShenJitFrontCopyBindDrop`. On the
branch: 550 audited statements (523 of p2/int f42d6c4 + 27), mutation pin 240 (229 + 11). No definition count changes
(source judge 148 of 955); the full-pipeline validated count is UNKNOWN (no full-pipeline judge exists).
Comparison with the binary is test evidence. Shen/JIT is not verified.

Heap image (lane-checked since r21-image-lane, the instance lemma closed; [SHEN-JIT-IMAGE.md](SHEN-JIT-IMAGE.md)): `rocq/JitImage.v` decodes the
pinned binary's image (`fd8485a5...`, the last 783096 bytes) in `scripts/check-shen-jit.sh`. Rocq proves
`image_code_ok` by `vm_compute`: 955 of 955 stage 0 code objects equal the code objects their image function cells
hold. It is closed under the global context, as is `image_mutants_caught`: the reader copies the image's bytes as
`byte` constructors and Rocq joins them, and the lane fails unless both print "Closed under the global context". `code_check_sound`, `check_def_sound`, `tally_sound` and `code_eqb_true` are in
`Audit_Jit` (527 statements) and closed. Two image mutants are proved caught, and the proof mutant
`ShenJitImageNoCodeEq` is added (mutation pin 230). `OB-JIT-IMAGE` stays partial:
- `-CODE` is partial behind the trusted `-READER`;
- `-INIT`: code part feasible, data part infeasible now;
- `-SEALING`: tested in the binary that sealed sites keep the load-time closure after a redefinition, so only an
  exclusion premise is feasible;
- `-READER` is open;
- `-FILE` is a premise only.

No validated count changes.

Pass split, wave 1b (opt-in, not gated): `rocq/JitNorm.v` and `rocq/JitNormStage0.v` model `lower.shen`'s normal form,
its erasure to KLambda, and a judge of the emit pass alone on witnesses `capture_passes.sh` regenerates. 174 of 955
stage 0 definitions are accepted at 0.6 since `=` against a symbol constant was admitted (133 before; 131 of 950 at 0.4), all with the front end unchecked: acceptance relates code to the erased witness, not to the source body.
Their statements are not in an audit count; `scripts/check-shen-jit-norm.sh` checks that they use no axioms.

r22-emit-check (branch `p2/r22-emit-check`, from `p2/int` `fe461f4`; code commits `6e39913` and `80a6415`, the latter adding every remaining lemma of JitEmitCheck to Audit_Jit). `rocq/JitEmitCheck.v` is the checker for JitEmitRel's Comp'. It ports JitLowerCheck's six functions over callbacks and falls back to the family hooks. Each family proves its hooks in graph form (`HookC_ok Rule_X h`) in its own rule file; this file lifts them with `Rule_X_all` and `Rule_X_map` and never inverts a Rule_X. Soundness is proved under the Section hypotheses `LiftC`/`LiftT`/`LiftO` and then instantiated. The Rocq-checked, closed statements are `check_emit_sound` (base hooks), `check_emit_sound_hooks` (any `Hooks` record), `check_emit_gen_sound`, `chk_sound`, `judge_emit_sound` and `lift_famC`/`lift_famT`/`lift_famO`: with every Lemma and Theorem of the file, 43 new audited statements, 751 in all. `rocq/JitEmitRel.v` gets appended definitions `inj_C_X`/`inj_T_X`/`inj_O_X` (the hook constructors as definitions, construction only), because the lane's emit gate forbids naming `C_X` outside that file. `tests/shen-jit/judge_hooks.sh` takes the hook module as its argument and uses `stage0_to_rocq.py --hooks` (append-only). There are three new mutants, and the `scripts/report.py` pin is now 271 (computed; `make report` not run). Evidence in buri-lps, Rocq 9.3, from `/work/p2-r22-emit-check`:
- lane, on `80a6415` (`/work/p2-r22-emit-check`): `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-emit-check-lane2 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` exited 0 in 2846 s. Results: emit syntactic gate 0 violations; 751 of 751 Closed under the global context, with no other output (`Audit_Jit.log` sha256 `be07c649c84733c7916092833e03cf2bcf4cfb6832d8a1dc12f1716fb8d93cb2`); rocqchk passed; emit term-level gate 0 violations over 466 constants of 5 modules; stage 0 148 accepted, 807 rejected, 0 unreadable of 955, as recorded; image step as recorded; differential NOT RUN. Log sha256 `755b145d11b9d5a9c365c7f97369e9ef3b30162f32eefd7f9ddb9bb7d0049fef`. An earlier run on `6e39913` (716 statements) also exited 0 (log sha256 `38a25d14ed5030ca1de1abf38f8dc53d2df117808af899602ae3f4a85b2c43a9`).
- judge_hooks, on `6e39913`'s JitEmitCheck.v (`80a6415` changes only Audit_Jit.v and its count): `JOBS=2 bash tests/shen-jit/judge_hooks.sh JitEmitCheck /tmp/p2-r22-emit-check-dev /lps/p6/sj/build/stage0 /tmp/p2-r22-emit-check-jh` exited 0 (`JUDGE_HOOKS_OK`). The dev build's JitEmitCheck.v, JitEmitRel.v, JitLowerCheck.v and JitLowerStage0.v are byte-identical to `6e39913` up to the Coq-to-Stdlib import rename. Under the base hooks the source judge accepts 148 of 955 stage 0 definitions, and its per-definition verdicts equal JitLowerStage0's judge on all 955 (gained 0, lost 0). `counts.txt` is identical to `tests/shen-jit/stage0-accepted.txt` (sha256 `194544620887d85ff0de060c3c2ce3520deabc35caeee47b2b6d2c68958baf4d`). Output sha256 `e967c75b6387de867af0e00d9f2b1b895bfd8a1e06c781320515c40bdd3fe6ef`. These are source-judge counts; the full-pipeline validated count is UNKNOWN (not run).
- mutants, on `6e39913`'s text, compiled against the first lane run's tree: `tests/mutate-shen-jit.py` generates 120 names, and the three new ones were compiled against the lane's tree. All three are rejected. `ShenJitEmitCheckLabel` fails in `stepC_sound`. `ShenJitEmitCheckHookRest` fails in `lift_orC`. `ShenJitEmitCheckMismatch` is refused by a type error at `liftC_Eq`, where `inj_C_Store` is not an Eq injection. Output sha256 `4ac6b7ceb78fd58f492fccb11f26e827217f6ecfd524120888548eb8a1e7773e`. The other 117 mutants were not rerun: UNKNOWN on this tree.
- not run: `make prove` (Rocq 8.18) and the full mutation suite: UNKNOWN.

r21-emit-check-land (integration, branch `p2/r21-emit-check-land` off `p2/int` `61f59e5`): `--no-ff` merge of `p2/r22-emit-check` `f1322a8` as `9e261bf`. Conflicts resolved by union: `rocq/Audit_Jit.v` keeps the two JitImageSealing lines and the 43 JitEmitCheck lines (753 statements), `rocq/audit.d/Audit_Jit.count` 753, `spec/obligations.json` keeps the r21-decision-intake entries and the r22-emit-check entry, README keeps the `b314bc7` `make report` record and states 753 and pin 272 as unmeasured by `make report`, SHEN-JIT.md's audit row is 753. Auto-merged: `rocq/modules.d/70-jit.list` (JitEmitCheck after JitEmitRel, the JitEmitRule* files and JitKRefCallNoTableCex), the `scripts/check-shen-jit.sh` FILES list, the `scripts/report.py` pin 272 (268 plus the four ShenJitEmitCheck mutants; the r22-emit-check entry above says 271, written before `ShenJitEmitCheckNoneAccept` was added), `tests/mutate-shen-jit.py` (121 names). The merge also carries r22-emit-check's 21 appended `inj_C_X`/`inj_T_X`/`inj_O_X` definitions in `rocq/JitEmitRel.v` (the hook constructors as plain definitions, construction only, append only; that entry marked them pending integrator approval, and this landing accepts them because JitEmitCheck needs them). No statement changed; no Rule_X is inverted outside its own JitEmitRule<X>.v (lane gates below). Evidence on `9e261bf` (`git archive 9e261bf | shasum -a 256` = `6bbdbc41d9d757d39ad25e93c1f3454f5bd4047d5fe8d1e5da42465851b28bfe`, extracted in buri-lps `/work/p2-r21-emit-check-land`, Rocq 9.3):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-emit-check-land-out timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 07:53:12Z to 08:26:12Z, LANE_RC=0, log sha256 `9a5e08e7811c772d1f87051749bad8a6c92c13e5ee3507cefaf2fa1c2fc4f54a`: emit syntactic gate 0 violations, 753 audited statements, `Audit_Jit.log` 753 lines all "Closed under the global context" (sha256 `da5047ef5957ecc5fecdf0da7e1dc72dd8e461eb6f52e6f818fd5d3bd3f80261`), rocqchk passed, emit term-level gate 0 violations over 466 constants of 5 modules, stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN.
- judge_hooks: `JOBS=2 bash tests/shen-jit/judge_hooks.sh JitEmitCheck /tmp/p2-r21-emit-check-land-out /lps/p6/sj/build/stage0 /tmp/p2-r21-emit-check-land-jh`, 08:26:31Z to 08:27:10Z, exit 0, `JUDGE_HOOKS_OK`: under the base hooks the source judge accepts 148 of 955 stage 0 definitions, per definition equal to JitLowerStage0's judge (gained 0, lost 0); `counts.txt` sha256 `194544620887d85ff0de060c3c2ce3520deabc35caeee47b2b6d2c68958baf4d`, equal to `tests/shen-jit/stage0-accepted.txt`; log sha256 `4471f39540a71f39faefadf463afe52575616484571dec8c187bd66e83e72b98`. These are source-judge counts, not validated counts.
- mutants: `python3 tests/mutate-shen-jit.py` (121 names), each compiled by `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-r21-emit-check-land-out Buri <name>.v` two at a time, 08:27:14Z to 08:55:43Z, after an unmutated control (`rocq/JitEmitCheck.v` as `CtlJitEmitCheck.v`) compiled with rc 0: 121 of 121 rejected with an `Error`, 0 accepted, 0 timeouts; log sha256 `f07c30c78399e7fc4eca7c6b71b3fd493a3b05ad35c87852ffa8db5bd6e4be3a`. The four new ones fail at their named lemmas: `ShenJitEmitCheckLabel` in `stepC_sound`, `ShenJitEmitCheckHookRest` in `lift_orC` (no applicable tactic), `ShenJitEmitCheckMismatch` at `liftC_Eq` (type error: `inj_C_Store` is not an `InjC JitEmitRuleEq.Rule_Eq`), `ShenJitEmitCheckNoneAccept` in `none_okC` (no primitive equality found). This is the first recorded rejection of `ShenJitEmitCheckNoneAccept`.
- not run on this tree, UNKNOWN: `make prove` and `make report` (Coq 8.18; JitEmitCheck's Section-hypothesis proofs are untested under 8.18), the differential, the full-pipeline judge (the validated count), `check-shen-jit-norm.sh`, `gate_tests.sh`. Commits after `9e261bf` on this branch change only docs and the ledger.

r21-front-land into p2/int (integration): `--no-ff` merge of `p2/r21-front-land` `a191624` into `p2/int` `51938e0` (which already had r21-emit-check-land) as `b4f9dc4`. Conflicts resolved by union, counts taken from the merged tree: `rocq/Audit_Jit.v` keeps the 43 JitEmitCheck lines and the 111 JitFront lines, 864 statements, equal to the sorted union of both parents' audit lines with no duplicates; `rocq/audit.d/Audit_Jit.count` 864 (audit.d total 1,825); `70-jit.list` and the lane's FILES list JitEmitCheck, then JitFrontCheck, JitFrontChainTest, JitFrontShare, JitFrontInline, JitFrontCopyFold; `tests/mutate-shen-jit.py` 143 names (121 + 22, none duplicated); `scripts/report.py` pin 294 (272 + 22, arithmetic); `stage0_to_rocq.py` keeps `--hooks` and `--share`/`--uncurry`/`DEEP_MODES`; SHEN-JIT.md's audit row 864; README states 864, pin 294 and 1,825 as counted, not measured by `make report`. `spec/obligations.json` auto-merged; a per-id check found it a superset of both parents (214 obligations), no field changed. No Rocq file other than the registries differs from either parent's version. Evidence on `b4f9dc4` (`git archive b4f9dc4 | shasum -a 256` = `076127a5a1ef885b6388f22d431b20faf62df3268902db2c8ad9a4510584876d`, extracted in buri-lps `/work/p2-int-mr21fl`, Rocq 9.3):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-int-mr21fl-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 10:28:35Z to 11:06:27Z, LANE_RC=0, log sha256 `5cc27784e4c1a244f377cc206d17dcc8b8b26bc54bcb45beadd1a09a40a02996`: emit syntactic gate 0 violations, 864 audited statements closed, `Audit_Jit.log` 864 lines all "Closed under the global context" and no other line (sha256 `478c2edb92e82b1a4d720d8d143d3eab728aa6a2accf306c564911c2c7e52e69`), rocqchk passed, emit term-level gate 0 violations over 466 constants of 5 modules, stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN.
- stage 0 judge: `JOBS=2 /lps/bin/rocq-slot bash tests/shen-jit/judge_split.sh /tmp/p2-int-mr21fl-lane /lps/p6/sj/build/stage0 /tmp/p2-int-mr21bl-capture/witness /tmp/p2-int-mr21fl-judge` (witness reused from r21-base-land's capture, hash `e45add98...`; this merge changes no capture input), JUDGE_RC=0, `src.counts` equal to `stage0-accepted.txt`; src 148, nf 150, tf 174; residuals regenerated (sha256 `81539e22...`) differ from `stage0-residuals.txt` only in the base-commit header line; log sha256 `44d752244ed72b41d2c96ac884b396a26af1f94185fe47965252276cc74b6042`.
- judge_hooks: `JOBS=2 bash tests/shen-jit/judge_hooks.sh JitEmitCheck /tmp/p2-int-mr21fl-lane /lps/p6/sj/build/stage0 /tmp/p2-int-mr21fl-jh`, 11:24:30Z to 11:25:04Z, exit 0, JUDGE_HOOKS_OK, 148 of 955, equal to JitLowerStage0's judge (gained 0, lost 0); log sha256 `4471f39540a71f39faefadf463afe52575616484571dec8c187bd66e83e72b98`.
- mutants: the 26 added since `61f59e5` (4 ShenJitEmitCheck, 22 ShenJitFront), each `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-int-mr21fl-lane Buri <name>.v`, two at a time, 11:08:22Z to 11:24:12Z: 26 of 26 rejected with an Error, 0 accepted, 0 timeouts; log sha256 `7487efd8caa6bcfb2f46467308b009fece0f66a445acd925344d3fc4d7591bb8`. The other 117 were not rerun on this tree (their modules are unchanged since `61f59e5`; evidence on the merged tree for them is UNKNOWN).
- Counts: 148 of 955 kernel definitions validated by the source judge; full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), `make report` (pin 294 is arithmetic), the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`.

r22-emit-sim (branch `p2/r22-emit-sim` off `p2/int` `fe461f4`; not merged, the integrator records the merge). `rocq/JitEmitSim.v` (new). Closed, as implications between statements: `call_preservation'_of_preservation'`, `preservation'_of_sim'` (from `sim'_statement` and the new `raise_resolve_statement`), `call_preservation'_of_sim'`, `call_preservation_src'_of_cp'` (from `call_preservation'_statement` and the new `clo_scoped_statement`, through `adequacy_tr` and `vrh_refl`), `call_preservation_src_old_of_cp'`. **FALSE as stated** (closed counterexamples at `cx_E`, `cx_pt`, sealed `[]`): `preservation'_statement`, `call_preservation'_statement`, `call_preservation_src'_statement` (`preservation'_false`, `call_preservation'_false`, `call_preservation_src'_false`), and `raise_resolve_statement` (`raise_resolve_false`). The cause is that SMs does not keep `m_next` fresh: a raise with no handler allocates over do's closure, and every end then fails FunRel'. The fix is emit-spec's. NOT proved: `sim'_statement` from the `sim_X` (slot-1 gap, `evalctx_slot1_void` and `ms'_slot1_frame`; and `KD'_hbind`), `clo_scoped_statement`, the instantiation (emit-assembly), `old_reflect_core_statement` (UNKNOWN), and `env_ok` necessity for the call statements (not demonstrable with empty hooks). Details are in [SHEN-JIT](SHEN-JIT.md). Evidence on the proof tree of `82679ef` (this docs-only commit changes no file under `rocq`, `scripts` or `tests`), in buri-lps, Rocq 9.3, from a `git archive` of `82679ef` in `/work/p2-r22-emit-sim`:
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-emit-sim-lane-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 22:50:41Z to 23:33:39Z, LANE_RC=0. Emit syntactic gate: 0 violations. 723 audited statements closed. rocqchk passed. Emit term-level gate: 0 violations over 348 constants of 5 modules. Stage 0: 148 accepted, 807 rejected, 0 unreadable of 955. Image step as recorded. Differential NOT RUN. Log sha256 `16ef46e8371406e3135fb5a3f493e80715c88da31c03d9da94c6803b07e517e8`. `Audit_Jit.log` sha256 `ba329c45e7841697deaee359713cdc449f9d1be84c3afe5d15d79cf0a42715a5` has 723 lines "Closed under the global context".
- mutants: `tests/mutate-shen-jit.py` generates 123 names. The six new `ShenJitEmitSim*` mutants (CloScoped, VrhDom, AdequacyRefl, RaiseStar, Slot1Any, FreshNext) were compiled against the lane's output: 6 of 6 rejected (RC=1 with an `Error:` line), 0 accepted. Log sha256 `af6c23aad90a342f8d8884b1d734267f6fc79085f67831361abf4012a669df20`. The other 117 were not rerun (UNKNOWN on this tree).
- NOT run, so UNKNOWN: `make prove` (Coq 8.18), `make report`, the full mutation suite, the differential lane, `gate_tests.sh`. The `scripts/report.py` pin 274 is computed (268 + 6).
- Counts: 148 of 955 (source judge). Full-pipeline validated: UNKNOWN (not run).

r22-sim-land (branch `p2/r22-sim-land` off `p2/int` `5f7fc96`): `--no-ff` merge of `p2/r22-emit-sim` `45dc6dc6412cdb2731ffcc7cc3b58bf8cb99005b` as `c0d5ba6`. This lands the emit-sim refutations on p2/int's line: `preservation'_false`, `call_preservation'_false`, `call_preservation_src'_false`, `raise_resolve_false` (and `fx_next`). Evidence only, not a decision; no statement changed, `rocq/JitEmitSim.v` byte-identical to `45dc6dc`, no other Rocq file differs from `5f7fc96` except `rocq/Audit_Jit.v`. Conflicts resolved by union: `rocq/Audit_Jit.v` 864 + 15 JitEmitSim lines = 879; `rocq/audit.d/Audit_Jit.count` 879 (audit.d total 1,840); `70-jit.list` and the lane's FILES put JitEmitSim after JitEmitInv; `tests/mutate-shen-jit.py` 149 names (143 + 6, none duplicated); `scripts/report.py` pin 300 (294 + 6, arithmetic); `spec/obligations.json` a superset of both parents (214 obligations, no scalar field changed). Evidence on `c0d5ba6` (`git archive c0d5ba6 | shasum -a 256` = `43aa0cf029d6317f6867d826980d9f85e4c4bdcb5a461d1e2b041d142d32ae41`, extracted in buri-lps `/work/p2-r22-sim-land`, Rocq 9.3):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-sim-land-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 11:31:35Z to 12:12:40Z, LANE_RC=0, log sha256 `7f26a8c1bd7033547d7608c199d4a9c9337a62fb00be4fe9a6125c3a1e3a4953`: tables match, emit syntactic gate 0 violations, 879 audited statements closed, rocqchk passed, `Audit_Jit.log` 879 lines all "Closed under the global context" and no other line (sha256 `14cf66a49e035c7d057ad3840d2ada27658188f04a0521e11f38bdec5e01671a`), the 15 JitEmitSim entries included; emit term-level gate 0 violations over 529 constants of 6 modules; stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge); image step as recorded; differential NOT RUN.
- mutants: `python3 tests/mutate-shen-jit.py` (149 names) in `/work/p2-r22-sim-land`; an unmutated control (`rocq/JitEmitSim.v` as `CtlJitEmitSim.v`) compiled with rc 0, then the 12 `ShenJitEmitSim*` mutants (the six of r22-emit-sim and the six emit-spec ones on `rocq/JitEmitInv.v`: CRest, TRest, ORest, SDrop, WSlot, AKill), each `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-r22-sim-land-lane Buri <name>.v`, two at a time, 11:47:27Z to 11:50:55Z: 12 of 12 rejected with an `Error` (rc 1), 0 accepted, 0 timeouts; log sha256 `d274c2a4bde4aeea3bf4d3e6a25a4aa154f72b66bc4d3f4026ca5b32404ab1ca`. The six of r22-emit-sim fail at their named lemmas: `ShenJitEmitSimFreshNext` in `fx_next` (unification: the raise now gives `VExn 2`), `ShenJitEmitSimAdequacyRefl` in `adequacy_tr`, `ShenJitEmitSimRaiseStar` in `preservation'_of_sim'` (proof not complete), `ShenJitEmitSimSlot1Any` in `evalctx_slot1_void` (congruence failed), `ShenJitEmitSimCloScoped` and `ShenJitEmitSimVrhDom` in `vrh_refl`. The other 137 were not rerun on this tree (UNKNOWN here).
- Counts: 148 of 955 kernel definitions validated by the source judge; full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), `make report` (pin 300 is arithmetic), the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`, judge_split and judge_hooks (this merge changes no judge input).

r22-sim-land into p2/int (integration): `--no-ff` merge of `p2/r22-sim-land` `f802162` (its merge `c0d5ba6` of `p2/r22-emit-sim` `45dc6dc`) into `p2/int` `130f4c1` (which already had r22-decide) as `8effc41`. The one conflict was `docs/decisions/p2-decisions.md`, the two item-10 table rows. It was resolved as the union of r22-decide's facts and r22-sim-land's: the corrected statements are on p2/r21-sms-fresh-fix `4ff09d1`, which is not an ancestor of p2/int; the refutations are on p2/int. A dated paragraph after item 10's r22-decide note records this. Item 10 stays OPEN. `spec/obligations.json` auto-merged (214 obligations; OB-JIT-LOWER-FRAGMENT carries both r22-decide's history entry and the JitEmitSim entry). The p2/int side changed no Rocq file, registry, script or test since `5f7fc96`, so the counts are r22-sim-land's, re-counted on the merged tree: `rocq/Audit_Jit.v` 879 `Print Assumptions` lines, `rocq/audit.d/Audit_Jit.count` 879, `tests/mutate-shen-jit.py` 149 names, `scripts/report.py` pin 300 (arithmetic, not measured), JitEmitSim after JitEmitInv in `70-jit.list` and the lane's FILES. No Rocq file differs from `c0d5ba6`. Evidence on `8effc41` (`git archive 8effc41 | shasum -a 256` = `641c957e855bd7d21c11f93d10476c4a75ad3ef1981020af7bbca81a2cd55524`, extracted in buri-lps `/work/p2-int-msim`, Rocq 9.3):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-int-msim-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 13:32:35Z to 14:14:42Z, LANE_RC=0, log sha256 `8064f7d95e732c0cc4c12108db772c8ea08d4608bdb2b2c13c176070d00dccdb`. Tables match. The emit syntactic gate reports 0 violations. 879 audited statements closed and rocqchk passed. `Audit_Jit.log` has 879 lines, all "Closed under the global context", and no other line (sha256 `14cf66a49e035c7d057ad3840d2ada27658188f04a0521e11f38bdec5e01671a`, identical to r22-sim-land's). The emit term-level gate reports 0 violations over 529 constants from 6 modules. stage0: 148 accepted, 807 rejected, 0 unreadable of 955, as recorded (source judge). The image step is as recorded. The differential was NOT RUN.
- stage 0 judge: `JOBS=2 /lps/bin/rocq-slot bash tests/shen-jit/judge_split.sh /tmp/p2-int-msim-lane /lps/p6/sj/build/stage0 /tmp/p2-int-mr21bl-capture/witness /tmp/p2-int-msim-judge` (witness reused, hash `e45add98...b69dd1`; this merge changes no capture input), JUDGE_RC=0, `src.counts` equal to `stage0-accepted.txt`; src 148, nf 150, tf 174. The residuals were regenerated (sha256 `9547110f...`) and differ from `stage0-residuals.txt` only in the base-commit header line. Log sha256 `411ec6fa5d360f9cfb4ff254b73377a12438387bc6675e0d570754c7794caead`.
- judge_hooks: `JOBS=2 /lps/bin/rocq-slot bash tests/shen-jit/judge_hooks.sh JitEmitCheck /tmp/p2-int-msim-lane /lps/p6/sj/build/stage0 /tmp/p2-int-msim-jh`, exit 0, JUDGE_HOOKS_OK, 148 of 955, equal to JitLowerStage0's judge (gained 0, lost 0); `counts.txt` sha256 `19454462...`; log sha256 `edc479d10af7cd4e45008fcdb9153cf50b02e177a94132f83be487686d67f3d2`.
- mutants: the 12 ShenJitEmitSim* (emit-sim's six and the six emit-spec ones), each `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-int-msim-lane Buri <name>.v`, two at a time, 14:17:32Z to 14:20:02Z: 12 of 12 rejected with an Error, 0 accepted, 0 timeouts; log sha256 `47fc1383d73ef4999ee2b595491f913c99c753b4d9833f35525b7557277db803`. The other 137 were not rerun on this tree (UNKNOWN here).
- Counts: 148 of 955 kernel definitions validated by the source judge; full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), `make report` (pin 300 is arithmetic), the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`.
r22-front-cutderef (branch `p2/r22-front-cutderef` off `p2/int` `5f7fc96`; code commit `50c6758`, `git archive 50c6758 | shasum -a 256` = `96e82328f5f1f6e1b06e81f8b83fd9aca2b9ec781da0c32a4cf8bf59bbb4daa9`, extracted in buri-lps `/work/p2-r22-front-cutderef`): the v0.6 Prolog rewrites in `rocq/JitFrontProlog.v`. cut-fail: `cut_rule_sound` (`D_wf -> rule_sound (cut_rule D)`, for every sealed and D): the source call `(shen.cut B L K (freeze (when false B2 L2 K2 C)))` anti-reduces by silent source steps (`ERel_anti`, then the new `ERel_push_run`) through shen.cut's and when's bodies in D to shen.cut's residual, and the target `(if U' A' false)` is related to it by `beq` (shen.cut's p2 read as L, p3 as K) and `KRel_andr_if`; no KRef transitivity. The rule reads shen.cut's body in the kernel's shape, when's `(if q1 _ false)`, `=` as `FPrim PEqual` and the kernel's do from D, and checks the call's variables against the scope. Limits, named: no `D_of` store holds `=` (no stage 0 row, not sealed, so `D_wf` excludes it; JitFrontD interface item 2, decision item 9), so the rule fires on no real D today; it is not registered in an assembled norm checker (nor is `bind_rule`); it does not call the recursive checker and is closed directly through `beq_sound`, as `bind_rule_sound` is, not first under Section hypotheses naming the compat statements. deref=: no rule; `deref_eq_unsound` (Rocq, closed) refutes KRef for the deref= pair with D holding the real bodies of shen.deref, shen.lazyderef, shen.pvar? (kernel's) and shen-jit.deref= (port's) in a store without `shen-jit.same?` (its `jit_rules` state): target raises `(XUndefinedFun shen-jit.same?)` in 78 steps, the source returns false in 150 and raises only resource errors (`star_reach_user`). Decision-gated (items 1 and 3). Seven new audited statements (`cut_rule_sound`, `ERel_push_run`, `KRel_andr_if`, `cut_run`, `cut_run2`, `star_reach_user`, `deref_eq_unsound`): Audit_Jit 871, audit.d total 1,832; four mutants (`ShenJitFrontPrologCutWhen`, `CutEq`, `CutSwap`, `CutScope`), 147 Shen/JIT mutant names, `scripts/report.py` pin 298 (294 + 4, arithmetic). Ledger: `OB-JIT-FRONT-PROLOG-CUTFAIL` open to partial (it depends on the open `OB-JIT-LOWER-FRONT`); `OB-JIT-FRONT-PROLOG-DEREFEQ` stays open, decision-gated. `scripts/check-shen tests/ledger.shen` on the edited ledger: `BURI_SUITE_OK ledger 62` (host, before the docs commit). Evidence on `50c6758`, Rocq 9.3:
- lane: `cd /work/p2-r22-front-cutderef && SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-front-cutderef-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 12:02:34Z to 12:41:10Z, LANE_RC=0, log sha256 `3323352ee8712ceddee9db04804eb0b69ae31fc613517b18fa7b11eb07bb9805`: emit syntactic gate 0 violations, 871 of 871 Closed under the global context and no other line (`Audit_Jit.log` sha256 `17e72d97f03a15e4a5e3004d729a18191c71d4e9ed84589010c76c46bae1d2d9`), rocqchk passed, emit term-level gate 0 violations over 466 constants of 5 modules, stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge), image step as recorded, differential NOT RUN.
- mutants: every `ShenJitFrontProlog*` name of `python3 tests/mutate-shen-jit.py` (11: the 7 of r1-f-prolog and the 4 new), each `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-r22-front-cutderef-lane Buri <mutant>.v`: 11 rejected with an Error, 0 accepted; the 4 new fail at their pinned Examples (`cut_rule_rejects_when_body`, `cut_rule_rejects_user_eq`, `cut_rule_accepts`, `cut_rule_rejects_scope`); the unmutated file under a fresh name compiles with rc 0; run log sha256 `40b500975b06bdd756e3052589756374b69643d34b6d018d5b4e7e0ac983d556`. The other 136 mutants were not rerun (their files are unchanged).
- scan (test, not proof): `python3 tests/shen-jit/stage0_to_rocq.py --prolog /lps/p6/sj/build/stage0 PScan.v <the 24 stage 0 files>`, compiled with `-Q /tmp/p2-r22-front-cutderef-lane Buri`, rc 0: `prolog_scan` over 955 bodies gives cut-fail 0 definitions (0 sites), deref= 0 (0), shen.cut with a frozen fourth argument 8 (16), bound-now 6 (25), let-frozen 5 (23), unified-now 4 (7); PScan.v sha256 `ffdf7be9640daa275d8a34768729ec10d671c56b2637c41f2c4f22e0fabb8968`, log sha256 `79d85df9da69db1055809ebcfaa94567cbe3f335b5d8db495b6173ccd37b3cd9`.
- count floor: T02 forecasts F-cut-deref at +0 in every mode (`spikes/pass-split/FORECAST.tsv`: src 148, direct 148, nf 150, tf 174, each +0), and neither rewrite fires in stage 0, so no forecast-accepted definition is left to explain.
- this docs commit changes no file under `rocq`, `scripts` or `tests` (`git diff --quiet 50c6758 HEAD -- rocq scripts tests`), so the evidence above applies to its proof tree. Counts: 148 of 955 (source judge, as recorded); full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), `make report` (pin 298 is arithmetic), the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`.

r22-front-cutderef into p2/int (integration): `--no-ff` merge of `p2/r22-front-cutderef` `54bef61c9b7b243313cb241263a1dfce2698afdd` (code `50c6758`, branched from `5f7fc96`) into `p2/int` `52898d1` (which has r22-decide and r22-sim-land) as `bf01a3a`. Conflicts resolved by union: `rocq/Audit_Jit.v` keeps the 15 JitEmitSim lines and the 7 JitFrontProlog lines (886 `Print Assumptions` lines); `rocq/audit.d/Audit_Jit.count` 886 (audit.d total 1,847, summed from the merged tree); `scripts/report.py` pin 304 (300 + 4, arithmetic, not measured); README, STATUS and SHEN-JIT's file table keep both sides. Auto-merged: `rocq/JitFrontProlog.v` (byte-identical to `54bef61`), `tests/mutate-shen-jit.py` (153 names, none duplicated), `spec/obligations.json` (214 obligations; `OB-JIT-FRONT-PROLOG-CUTFAIL` partial, `OB-JIT-FRONT-PROLOG-DEREFEQ` open). No change to `stage0-accepted.txt`, `70-jit.list` or the lane's FILES. Evidence on `bf01a3a` (`git archive bf01a3a | shasum -a 256` = `b67e5e9ab62a8cec5b07f81aac1b3380372c40d92243a8f32252727e4c7e6c8e`, extracted in buri-lps `/work/p2-int-mcut`, Rocq 9.3):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-int-mcut-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 14:21:31Z to 15:07:06Z, LANE_RC=0, log sha256 `e70391ab5c0e53328c0d1c525dd766bb81e1aeea2ffd687fa014fee01583b1e2`. Tables match; emit syntactic gate 0 violations; 886 audited statements closed, rocqchk passed; `Audit_Jit.log` 886 lines all "Closed under the global context" and no other line (sha256 `7329794e791a026333d1f5d294f7f006cce2aaa46289933464e863521b4cc66a`); emit term-level gate 0 violations over 529 constants of 6 modules; stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge); image step as recorded; differential NOT RUN.
- stage 0 judge: `JOBS=2 /lps/bin/rocq-slot bash tests/shen-jit/judge_split.sh /tmp/p2-int-mcut-lane /lps/p6/sj/build/stage0 /tmp/p2-int-mr21bl-capture/witness /tmp/p2-int-mcut-judge` (witness reused; this merge changes no capture input), JUDGE_RC=0, `src.counts` equal to `stage0-accepted.txt`; src 148, nf 150, tf 174 of 955. Log sha256 `140360c2c0e8245ff4e8ae08f9c8a94efd4877281463a39b8e09517cd6c32390`.
- mutants: the 11 `ShenJitFrontProlog*` names of `python3 tests/mutate-shen-jit.py` (153 names), each `/lps/bin/rocq-slot timeout 2400 rocq compile -Q /tmp/p2-int-mcut-lane Buri <name>.v`: 11 of 11 rejected with an Error (rc 1), 0 accepted; the 4 new ones fail at their pinned Examples (lines 266, 271, 247, 257); the unmutated control (`CtlProlog.v`) compiles with rc 0. Log sha256 `2c1b20771493ad0e3cdee33a1b498f4aa4ee52cedaa178609413204f8f7e1694`. The other 142 were not rerun on this tree (UNKNOWN here).
- Counts: 148 of 955 kernel definitions validated by the source judge; full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), `make report` (pin 304 is arithmetic), the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`, judge_hooks.

r22-front-inline-guard (branch `p2/r22-front-inline-guard` off `p2/int` `130f4c1`, 12 November 2026, docs and ledger only):
decision item 8 (guarded inline and bind statements) is OPEN, with no answer from Reuben, so no Rocq file and no statement
changed. `inline_site_sound_statement` and `bind_site_sound_statement` stand, refuted. The soundness of `inl_site_g` and
`bind_site_g` is NOT proved and was not attempted. The 528 stage 0 definitions with an inlining marker (census) are filed
as residuals under `OB-JIT-LOWER-OPTIMIZATIONS`, citing item 8. They overlap other residual classes and are not additive.
Count floor: the 23 definitions T02 forecasts under F-inline beyond the merged 148 are rejected by the item 8 gate (census:
alpha-only sites, none needs fold). Audit_Jit and the mutation pin are unchanged. Counts: 148 of 955 (source judge);
full-pipeline validated: UNKNOWN.
- lane on `32bab55`: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-front-inline-guard-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` (container buri-lps, tree /work/p2-r22-front-inline-guard), 13:34:09Z to 14:14:37Z, LANE_RC=0, log sha256 `1adae0c822abc9d5c59772290489444be872043150f01668a54d3e17a0b02d45`: emit non-inversion 0 violations, 864 audited statements closed, rocqchk passed, `Audit_Jit.log` 864 lines all "Closed under the global context" (sha256 `478c2edb92e82b1a4d720d8d143d3eab728aa6a2accf306c564911c2c7e52e69`, equal to r21-front-land's), stage0 148 accepted, 807 rejected, 0 unreadable of 955 (source judge), as recorded; differential NOT RUN (SKIP_DIFF). NOT RUN, UNKNOWN: `make prove`, the mutation suite (no Rocq change, no mutant added), `tests/ledger.shen`, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`.

r22-front-inline-guard into p2/int (integration): `--no-ff` merge of `p2/r22-front-inline-guard` `1f8fc0b` (docs and ledger only, branched from `130f4c1`) into `p2/int` `0e7b810` (which has r22-decide, r22-sim-land and r22-front-cutderef). The one conflict was this file's entry list, resolved by keeping both sides. `docs/SHEN-JIT.md` and `spec/obligations.json` auto-merged; the ledger is a superset of both parents (214 obligations, no scalar field changed; `OB-JIT-LOWER-OPTIMIZATIONS` stays open with the item 8 history entry). The merge changes no file under `rocq`, `scripts` or `tests` and not README, so the counts are p2/int's, re-read from the merged tree: `rocq/Audit_Jit.v` 886 `Print Assumptions` lines, `rocq/audit.d/Audit_Jit.count` 886, `scripts/report.py` pin 304 (arithmetic, not measured), `stage0-accepted.txt` unchanged. The lane evidence quoted in the entry above was taken on the 864-statement tree `32bab55`, not on p2/int; evidence on the merged tree follows.
Evidence on `bce6565` (`git archive bce6565 | shasum -a 256` = `ccdc6a47505ee80e1bb419eed097f642ac3677c18071713aabdb4b9488393534`, extracted in buri-lps `/work/p2-int-minl`, Rocq 9.3):
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-int-minl-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 15:19:27Z to 16:02:25Z, LANE_RC=0, log sha256 `e70391ab5c0e53328c0d1c525dd766bb81e1aeea2ffd687fa014fee01583b1e2` (identical to the r22-front-cutderef merge's). Tables match; emit non-inversion 0 violations; 886 audited statements closed, rocqchk passed; `Audit_Jit.log` 886 lines all "Closed under the global context" and no other line (sha256 `7329794e791a026333d1f5d294f7f006cce2aaa46289933464e863521b4cc66a`, identical to `bf01a3a`'s); emit term-level gate 0 violations over 529 constants of 6 modules; stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge); differential NOT RUN.
- stage 0 judge: `JOBS=2 /lps/bin/rocq-slot bash tests/shen-jit/judge_split.sh /tmp/p2-int-minl-lane /lps/p6/sj/build/stage0 /tmp/p2-int-mr21bl-capture/witness /tmp/p2-int-minl-judge` (witness reused, `e45add98...b69dd1`; this merge changes no capture input), 16:02:25Z to 16:04:20Z, JUDGE_RC=0, `src.counts` equal to `stage0-accepted.txt`; src 148, nf 150, tf 174 of 955; log sha256 `140360c2c0e8245ff4e8ae08f9c8a94efd4877281463a39b8e09517cd6c32390`. Residuals regenerated with `tests/shen-jit/stage0_residuals.py` (sha256 `4affdeb9...`) differ from `stage0-residuals.txt` only in the base-commit header line, so the 331 and 343 row counts cited by the item 8 ledger entry stand.
- ledger: `scripts/check-shen tests/ledger.shen` on the merged tree (host): `BURI_SUITE_OK ledger 62`.
- Counts: 148 of 955 kernel definitions validated by the source judge; full-pipeline validated: UNKNOWN. NOT RUN, UNKNOWN: `make prove` (Coq 8.18), `make report` (pin 304 is arithmetic), the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`, judge_hooks, the mutation suite (no mutant added; none rerun on this tree).

r22-sms-land (branch `p2/r22-sms-land` off `p2/int` `52898d1`): item 10 (corrected SMs / `m_next` statements) is OPEN at `52898d1`: no answer from Reuben is recorded in `docs/decisions/p2-decisions.md` or `spec/obligations.json` on `52898d1` or on any `p2/*` branch tip (checked with `git grep`), so by the task's own condition nothing was landed. No statement in `rocq/JitEmitInv.v` changed, and no Rocq file, registry, script or test differs from `52898d1` (or from `8effc41`). The corrected statements stay on p2/r21-sms-fresh-fix `d2041f6`, unmerged. `call_preservation_src'` (DoD (1)) stays unmet: it is refuted as stated on p2/int (`JitEmitSim.call_preservation_src'_false`), and its truth over the corrected SMs is UNKNOWN. `old_reflect'_statement` is not settled (UNKNOWN). Docs and ledger only: a dated paragraph under item 10 in `docs/decisions/p2-decisions.md` and one `history` entry under OB-JIT-LOWER-FRAGMENT in `spec/obligations.json` (status unchanged, open). Counts unchanged: Audit_Jit 879, `tests/mutate-shen-jit.py` 149 names, pin 300 (arithmetic); 148 of 955 kernel definitions accepted by the source judge as recorded; full-pipeline validated count UNKNOWN.
- lane on `68ce931` (`git archive 68ce931 | shasum -a 256` = `d9b5e954941cfe8aa78fdb8da7a666534962fac64817b5d438c42c6def4e7a9f`, extracted in buri-lps `/work/p2-r22-sms-land`, Rocq 9.3): `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-sms-land-lane timeout 7200 /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, 14:21:47Z to 15:07:11Z, LANE_RC=0, log sha256 `7f26a8c1bd7033547d7608c199d4a9c9337a62fb00be4fe9a6125c3a1e3a4953` (byte-identical to r22-sim-land's log). Tables match; emit syntactic gate 0 violations; 879 audited statements closed, rocqchk passed; `Audit_Jit.log` 879 lines, all "Closed under the global context", no other line (sha256 `14cf66a49e035c7d057ad3840d2ada27658188f04a0521e11f38bdec5e01671a`, identical to `8effc41`'s); emit term-level gate 0 violations over 529 constants of 6 modules; stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge); image step as recorded; differential NOT RUN.
- lane rerun on `556bdbf` (docs-only over `68ce931`; `git archive 556bdbf | shasum -a 256` = `a92d05ae677c17056d44dede5c6ba99332734cef5ba85fd1344eb4fc3af634a0`, extracted in buri-lps `/work/p2-r22-sms-land-r2`, Rocq 9.3), after a verifier's run could not finish in time: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r22-sms-land-r2-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, finished 15:53:57Z, LANE_RC=0, log sha256 `c157e55cf4737427bbec5e980324f56c72ac1f27aaa77565e64c295d86a9a039`. Tables match; emit syntactic gate 0 violations; 879 audited statements closed, rocqchk passed; `Audit_Jit.log` 879 lines, 0 lines without "Closed under the global context" (sha256 `14cf66a4...671a`, same as on `68ce931`); emit term-level gate 0 violations over 529 constants of 6 modules; stage0 148 accepted, 807 rejected, 0 unreadable of 955 as recorded (source judge); image step as recorded; differential NOT RUN.
- Mutants: none run. `ShenJitEmitInvFreshDropped` belongs to the approved alternative of this task (corrected SMs landed) and does not apply, since nothing was landed; the 149 names were not rerun on this tree (UNKNOWN here). NOT RUN, UNKNOWN: `make prove`, `make report`, the differential, the full-pipeline judge, `check-shen-jit-norm.sh`, `gate_tests.sh`. Full-pipeline validated count: UNKNOWN.

r22-sms-land into p2/int (integration): `--no-ff` merge of `p2/r22-sms-land` `406bbe99b43144b9d4482d4db5c3b01fa388733c` (docs and ledger only, branched from `52898d1`) into `p2/int` `3220e79` (which has r22-decide, r22-sim-land, r22-front-cutderef and r22-front-inline-guard). Item 10 is still OPEN on p2/int `3220e79` (decision table row 10), so the branch's "not approved, nothing landed" path still holds on the merged tree. The one conflict was this file's entry list, resolved by keeping both sides. `docs/decisions/p2-decisions.md` and `spec/obligations.json` auto-merged; the ledger is a superset of both parents (one added `history` entry under `OB-JIT-LOWER-FRAGMENT`, status unchanged, open). The merge changes no file under `rocq`, `scripts` or `tests` and not README, so the counts are p2/int's, re-read from the merged tree: `rocq/Audit_Jit.v` 886 `Print Assumptions` lines, `rocq/audit.d/Audit_Jit.count` 886, `scripts/report.py` pin 304 (arithmetic, not measured), `stage0-accepted.txt` unchanged. The branch entry above quotes 879, 149 names and pin 300: those are its base `52898d1`'s, not p2/int's. Its lane evidence was taken on the 879-statement trees `68ce931` and `556bdbf`, not on p2/int; evidence on the merged tree is recorded in a follow-up docs commit.

#### From `p2/r21-sms-fresh-fix`, merged into `p2/int` by the main session on 2026-11-12

The branch's own status text, kept verbatim. Counts in it are the branch's; after the merge the Shen/JIT audit module is 915 statements and the pin 306.

r21-sms-fresh-fix (branch `p2/r21-sms-fresh-fix` off `p2/int` `61f59e5`, with `p2/r22-emit-sim` `45dc6dc` merged in by `fca6c3f`. Its merge into `p2/int` is the integrator's).

**What changed.**
- `SMs` keeps `m_next` fresh: `JitEmitInv.Fresh` and the new field `sm_fresh`.
- `preservation'_statement`, `call_preservation'_statement`, `call_preservation_src'_statement` and `raise_resolve_statement` are corrected. Their text is unchanged, and the relation they range over now keeps `m_next` fresh.
- The pre-repair text is kept as `*_v1`. r22-emit-sim's four `*_false` theorems now refute the `*_v1` text, and are still closed.
- New closed lemmas: `sms_alloc`, `sms_raise_final`, `fx_not_sm` and `fresh_needed`.
- The implications are re-proved against the corrected statements. The old-fragment corollary `call_preservation_src_old_of_cp'` now targets `call_preservation_src_old_fresh_statement`: the old statement with `GvalsRel [] s m` and `Fresh m` added.

**NOT reached:** a corollary to the byte-identical `JitKRef.call_preservation_src_statement` (4a7346e).
- `fresh_needed` (closed) shows why: the old premises hold at `fx_m`, yet no `SM` relates it.
- Adding `Fresh m` is decision item 10: OPEN, no sign-off from Reuben.

**Evidence** on commit `04ffd08`. This docs-only commit changes nothing under `rocq`, `scripts` or `tests`.
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-sms-fresh-fix-lane-out /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` on a `git archive` of `04ffd08` in buri-lps, Rocq 9.3, 08:10:41Z to 08:54:29Z. Result:
  - LANE_RC=0;
  - emit syntactic gate: 0 violations;
  - 741 of 741 Closed under the global context (`Audit_Jit.log` sha256 `ca3ee1382c490074a5484e0d440965cd40a9958a37d0ba737d7630d21c2b6129`);
  - rocqchk passed;
  - emit term-level gate: 0 violations over 388 constants of 5 modules;
  - stage 0: 148 accepted, 807 rejected, 0 unreadable of 955, as recorded (source judge);
  - image step as recorded;
  - differential NOT RUN.
  
  Log sha256 `61a227d416e40b028ca556a50cdd7dabbb2bea8281572d30ae2b65b1399b4b86`.
- mutants: the 45 `ShenJitEmit*` mutants that `tests/mutate-shen-jit.py` generates on `04ffd08` were compiled with Rocq 9.3 under rocq-slot (-P2) against the same sources. All 45 were rejected, 0 accepted. They include:
  - `ShenJitEmitInvFreshDropped`: `sms_alloc` fails;
  - `ShenJitEmitInvFreshOneKey`: `fresh_used_lt` fails;
  - `ShenJitEmitSimFreshNext`: `fx_next` fails.
  
  sha256 of the concatenated logs `7c2941ffdbb80454d8fcbb62ddd0352d7b0103c97273b9c54a9c1b09091489b2`. The other 80 mutants were not rerun, so their status is UNKNOWN on this tree.
- Counts: 741 audited statements. Mutation pin 276 (274 + 2), computed.
- NOT run, so UNKNOWN: `make prove` (Coq 8.18), `make report`, the full mutation suite, the differential, `gate_tests.sh`, `check-shen-jit-norm.sh` and the full-pipeline judge. The count of kernel definitions validated out of 955 is therefore UNKNOWN; the source judge accepts 148 of 955.

r21-sms-fresh-fix fix round 1 (Rocq commit `df4175f` on `bf727e0`).

**What changed.**
- The base (`fca6c3f`) statements of `preservation_old_of_new`, `call_preservation_old_of_new`, `call_preservation_src_old_of_new`, their primed versions, `call_preservation_src_old_of_new''` and `JitEmitSim.call_preservation_src_old_of_cp'` are restored verbatim. Each is proved from its target (`preservation_old_holds`, `call_preservation_old_holds`, `call_preservation_src_old_holds`) and does not use its hypotheses. They are NOT evidence that the corrected statements recover the old ones.
- The Fresh-premise routes through the corrected statements keep their proofs under new names: `*_old_fresh_of_new`, `*_old_fresh_of_new'`, `call_preservation_src_old_fresh_of_new''` and `JitEmitSim.call_preservation_src_old_fresh_of_cp'`.
- `sm_embed` and `ms_embed` keep `Fresh m`, because their base text is false over the repaired `SM`/`MS'`. The refutations are `JitEmitSim.sm_embed_text_false` and `ms_embed_text_false` (closed, at `fx_m`, through `ms'_sm`). The base text over the relation it spoke of is kept as `sm_embed_v1` and `ms_embed_v1`.
- 13 new audited statements, 754 in all. The pin stays 276 (no new mutants). The descriptions of `ShenJitEmitReflectTrace`, `ShenJitEmitReflectSrcTrace` and `ShenJitEmitOldGvalsDropped` now name the theorem that actually fails.

**Still NOT reached:** a corollary from the corrected `call_preservation_src'_statement` to the byte-identical `JitKRef.call_preservation_src_statement` (4a7346e) that uses its hypothesis.
- The Rocq counterexamples to instantiation are `JitEmitSim.fresh_needed` and, from the base, `JitEmitInv.gvals_needed`. Both are closed. In each, the old premises hold at a machine that the new invariant relates at no mu.
- Decision item 10 was sent to main, because r21-decision-intake was not addressable. It is OPEN, with no sign-off from Reuben. The options are:
  - (a) accept `Fresh m` and `GvalsRel [] s m` as the extra premises of the recovery target;
  - (b) fund a normalization lemma (GvalsRel may still block it);
  - (c) change the relation or the requirement.

**Evidence** on commit `df4175f`. The following docs-only commit changes nothing under `rocq`, `scripts` or `tests`.
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-sms-fresh-fix-r1-lane /lps/bin/rocq-slot bash scripts/check-shen-jit.sh`, run on a `git archive` of `df4175f` in buri-lps under Rocq 9.3. Results:
  - LANE_RC=0;
  - 754 audited statements Closed under the global context (`Audit_Jit.log` sha256 `b5f568a5d68604fbfa73d355440df77d89e24f761575d998fa38208f4946b3eb`);
  - rocqchk passed;
  - emit term-level gate: 0 violations over 401 constants;
  - stage 0: 148 accepted, 807 rejected, 0 unreadable of 955 (source judge);
  - differential NOT RUN.

  Log sha256 `d4894a8ab46aeb536b60681299116f1c8fceb1b6bc5e28708233d534553b4549`.
- mutants: all 45 `ShenJitEmit*` mutants generated on `df4175f` were rejected (Rocq 9.3, rocq-slot). They include:
  - `ShenJitEmitInvFreshDropped` (`sms_alloc` fails);
  - `ShenJitEmitInvFreshOneKey`;
  - `ShenJitEmitOldGvalsDropped` (`preservation_old_fresh_of_old` fails);
  - `ShenJitEmitReflectTrace` (`preservation_old_fresh_of_new` fails);
  - `ShenJitEmitReflectSrcTrace` (`call_preservation_src_old_fresh_of_new` fails).

  sha256 of the concatenated logs `dfbb9c9118f9759533849d44a58b9c9f74718a31ea3ca1e9f4b92fafc3920711`. The other mutants were not rerun: UNKNOWN on this tree.
- NOT run, so UNKNOWN: `make prove` (Coq 8.18), `make report`, the full mutation suite, the differential, `gate_tests.sh`, `check-shen-jit-norm.sh` and the full-pipeline judge. The number of kernel definitions validated out of 955 is UNKNOWN.

r21-sms-fresh-fix fix round 2 (commit `4ff09d1` on `b102be7`; comments and the decision record only, no statement or proof changed).

**What changed.**
- Framing corrected in `rocq/JitEmitSim.v`. `fresh_needed` and `gvals_needed` refute direct instantiation of the corrected statement at the old premises. They are NOT counterexamples to recovering the old statement: `JitKRef.call_preservation_src_statement` is proved outright (`JitKRefFund.call_preservation_src`), so "corrected implies old" holds trivially, which is why the base-named `*_old_of_new` corollaries typecheck with their hypotheses unused. Those corollaries are kept for name preservation only and are not evidence.
- A non-vacuous route (normalize the machine, apply the corrected statement, transfer the run back) is named with its obstacles and NOT built: the old fragment's raise allocates at `m_next`; the transfer needs `B.next` agreement on machines differing in `m_next` and `m_gval`, carried along the run; store globals with no `VRh` image may leave no normalized machine.
- Decision item 10 in `docs/decisions/p2-decisions.md` now names the corrected statements, the `Fresh m` premise of `sm_embed`/`ms_embed`, the `*_v1` copies and the `_text_false` refutations. `r21-decision-intake` is not an addressable agent, so the entry is written on this branch for the integrator. Status OPEN, no sign-off from Reuben.

**Still NOT reached (acceptance not met):** a Closed corollary from the corrected `call_preservation_src'_statement` to the byte-identical 4a7346e `JitKRef.call_preservation_src_statement` that uses its hypothesis.

**Evidence** on commit `4ff09d1`.
- lane: `SKIP_DIFF=1 JIT_OUT=/tmp/p2-r21-sms-fresh-fix-r2-lane /lps/bin/rocq-slot bash scripts/check-shen-jit.sh` on a `git archive` of `4ff09d1` in buri-lps, Rocq 9.3: LANE_RC=0; 754 of 754 audited statements Closed under the global context (`Audit_Jit.log` sha256 `b5f568a5d68604fbfa73d355440df77d89e24f761575d998fa38208f4946b3eb`); rocqchk passed; emit term-level gate 0 violations over 401 constants; stage 0: 148 accepted, 807 rejected, 0 unreadable of 955 (source judge); differential NOT RUN. Log sha256 `d4894a8ab46aeb536b60681299116f1c8fceb1b6bc5e28708233d534553b4549` (identical to the `df4175f` log; only comments changed).
- mutant: `ShenJitEmitInvFreshDropped` (`sm_fresh : True`) applied to `JitEmitInv.v` of `4ff09d1` and compiled with Rocq 9.3 under rocq-slot: rejected (RC 1, `sms_alloc` fails at line 377). Log sha256 `c5970c55fbb98fefc1c38e0689fef3ca238129aae906e7fdfb843f09ecbadf58`. The other mutants were not rerun on `4ff09d1`: UNKNOWN on this tree.
- NOT run, so UNKNOWN: `make prove`, `make report`, the full mutation suite, the differential, `gate_tests.sh`, `check-shen-jit-norm.sh` and the full-pipeline judge. The number of kernel definitions validated out of 955 is UNKNOWN.
