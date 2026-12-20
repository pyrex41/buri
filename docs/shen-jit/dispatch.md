# RV64 dispatch evidence for Shen-JIT v0.21

Run `make hol-jit-entry021 SHEN_JIT_REPO=../shen-jit` with the locked
Git object available. This checks source blobs, rebuilds local HOL4 models,
reconstructs all 42 registered model proofs and replays the captured data.
The [result ledger](../../migration/production-replay.json) records local
HOL4 conclusions. The original release inventory remains the statement
baseline and retains its pre-discharge UNKNOWN labels.
The historical model supplies types and comparison cases. The production
guard, format 8 float vectors, sealed lookup and inline invalidation
controls describe local operations. None establishes refinement of C.
The sealed lookup groups non-procedures together. The inline model assumes
valid installed sites and distinct records and omits track_compiled.

## Reproduction

The locked executable is the v0.21 **RV64 arena build**. Its inputs
differ from the upstream C checkout. The [build script](../../ports/shen-jit/v021/build-rv64.sh)
selects arena files, changes the huge-page guard, applies scalar and TLS
patches, and installs the scalar vector header. `make hol-jit-entry021`
reconstructs [seven overlay inputs](../../migration/rv64-overlay.json)
from Git blobs and checks their hashes against the build directory
retained alongside the locked ELF. This check does not run the compiler.

Source references below use upstream lines. The scalar patch adds six
lines before the arity error function and 30 in total before the entry
emitter. In the patched file the error helper begins at 494, the mismatch
target is selected at 4331–4332, the stub is emitted at 4751–4755 and
the pointer is published at 4782.

Two linux/arm64 Docker builds with fresh Zig caches and shared Ubuntu
package provenance matched the four hashes in ports/shen-jit/v021.lock.json.
Both reported the musl prototype warning. Build log digests are provenance
only. A separate stage-0 capture reproduced the forms and bytecode files.
The generated driver and run log differ. The primitive inventory counts
41,518 symbolic calls. Execution coverage remains unknown.

For the dispatch probe, run the locked ELF in the build environment with
its lib directory alongside bin, the fixture tests/shen-jit/entry-v021.shen
as entry.shen, and an empty writable /tmp. Use QEMU user mode 8.2.2.

```sh
SHEN_JIT_PERF_MAP=1 qemu-riscv64 -R 0x100000000 -one-insn-per-tb \
  -d in_asm,exec,nochain,cpu \
  -dfilter 0x13b110..0x13b169,0x13d830..0x13d86d,0x13df60..0x13df9d,0x13a73c..0x13a73d,0x13a874..0x13a875,0x13a964..0x13a965,0x8b658..0x8b659 \
  -D events bin/shen-jit eval -m native -l entry.shen
```

Run `python3 scripts/check-rv64-dispatch.py events /tmp/perf-123.map`
with the actual same-run map filename to check the entry points and
all projected rows. This compares supplied logs and cannot authenticate
which executable produced them. Sizes
overlap. Addresses can move with launch configuration. For each Trace
record use the CPU dump's matching guest PC and pre-dispatch registers.
Reverse the corresponding in_asm instruction hex into memory byte order.
Two runs agreed on all columns of migration/rv64-entry.tsv. The metadata
records log hashes. The raw logs are local and unnecessary for HOL replay.

| First PC | Dispatch rows (one-based) | Final x10 | Observed path |
| --- | --- | --- | --- |
| 13b110 | 1–19 | 164 | select, tagged 41 |
| 13b110 | 20–41 | 292 | select, tagged 73 |
| 13b110 | 42–50 | 292 | select, tagged 73 |
| 13d830 | 51–68 | 36 | dyn-bin, add |
| 13df60 | 69–86 | 20 | dyn-bin, subtract |

HOL4 checks 81 adjacent PCs and projected register transitions. A fixed
table of 101 observed instruction halfwords supplies all 86 fetches.
Fetch rejects odd PCs and holes, and assembles 32-bit instructions low
halfword first. A separate table of 14 aligned 64-bit data words accounts
for all 16 loads across the five segments. Both tables were reconstructed
from the trace. The two arithmetic paths reuse the same operand and return
address slots. A changed load result must still agree with the fixed table.

At each final compressed JR, the model computes the target from x6 and
checks that the eight projected registers are unchanged. In path order
the predicted PCs are `13a73c`, `13a874`, `13a964`, `8b658` and `8b658`.
Two expanded runs observed these exact PCs as the next filtered dispatches.
For each JR the log checker compares all 32 integer registers across the
pair. It skips unrelated visits to those addresses outside the pairs.
HOL4 compares the next PC and eight projected registers against
`migration/rv64-exits.tsv`. The instruction at the destination is recorded
only. Filtering can hide intervening instructions and a pre-dispatch event
does not establish retirement. The original narrower logs lack this evidence.
Use the expanded filter above to reproduce the current check.
Ground controls reject a missing halfword, odd PC, incorrect load result
and incorrect jump destination.

These are ground consistency checks. Unlisted registers default to zero
at each snapshot. Neither table independently establishes the contents
of machine memory, permissions, cache coherence or instruction retirement.
Execution across filtered gaps and refinement of this instruction subset
to RV64GC remain open. Production correctness is UNKNOWN.

## Arithmetic obligations

HOL4 checks the two ten-instruction segments against the captured PCs
and instruction words, starting at 13d83e and 13df6e. The two proved
contracts quantify over all incoming registers in this local model.
They require exit at offset 48 for non-fixnums or signed overflow, and
offset 38 with the exact signed tagged result otherwise. The interpreter
stops on a PC mismatch. It is specific to these straight-line segments.
Six ground controls include tag misses and overflow. The captured paths
exercise only 7 + 2 and 7 − 2. The contracts exclude the preceding loads,
fallback handlers and installation of dynamic code.

## Direct guest memory samples

Use the pinned linux/arm64 Ubuntu image and a directory containing just
QEMU 8.2.2 and libglib-2.0.so.0 from the capture environment. The ELF,
fixture, lib tree, tool directory and container identity are bound by
the release lock and `migration/rv64-entry.json`.

```sh
docker pull ubuntu@sha256:b70dd3c4c01054b2d52f59986b17a9b070612a0a8eee1bc8a8dde885bd120e18
python3 scripts/capture-rv64-memory.py "$RV64_ELF" "$SHEN_JIT_REPO/lib" "$QEMU_DIR" > _build/memory.tsv
cmp _build/memory.tsv migration/rv64-memory.tsv
```

Two fresh runs produced identical TSVs and guest exit status zero. Each
run used QEMU's debugger inside a container without external networking.
After each entry breakpoint the client stepped one instruction at a time,
including the final JR, and read guest bytes before execution. It checked
the eight projected registers and PC against the dispatch observations.
The 91 samples include five destination instructions, with no outgoing
step claimed for those five. There are 16 eight-byte reads at 14 addresses.

HOL4 replays the stored bytes without Docker. Each guest_memory theorem
checks a path's PCs and instruction words against the separate dispatch
trace. For each decoded load it recomputes the effective address from the
snapshot and checks the sampled little-endian value against read_trace.
Non-loads must have no data sample. This supplies direct observations for
the fixed tables. Both experiments depend on QEMU. Debugger access does
not establish guest permissions, cache synchronization, hardware behavior
or a universal invariant over the runtime heap.

## Arithmetic entry through return

The [function model](../../hol4/buriRVFunction021Script.sml) starts at
`13d830` or `13df60` and fetches the next instruction at the computed PC.
The fixed code comes from the two captured dynamic functions. Each data
read uses a separate memory parameter. The model takes x18 as the first
argument, x12 as the argument count and x8 as the aligned frame address.
The second operand is at x8 + 24 and the return slot is at x8.

| Steps | Condition | Required observation |
|---|---|---|
| 2 | Count differs from two | Fall through to offset 6 |
| 7 | Either operand fails the fixnum tag check | Branch to offset 62 |
| 14 | Signed tagged result overflows | Branch to offset 62 |
| 18 | Both tags valid and signed result fits | Result in x10 and x18, return PC with bit zero cleared |

The four proved statements in `Entry021-review-function` cover the two
operations, the count mismatch, and agreement between a 32-register list
and direct register functions at every finite step bound. Successful
frame reads are explicit premises of the arithmetic claims. The argument
and return slots are assumed readable even on slow exits. The model
stops before executing caller or slow-handler instructions. A wrong count
does not establish that fallback succeeds. The memory parameter has no
write transitions and supplies no permission or lifetime guarantees.

Ground controls exercise each exit, missing memory and an incorrect return
target. Only the two successful arithmetic paths have direct guest samples.
Correspondence with the full ISA, production emission, frame construction
and reachable memory remains open.

### Conditional execution from installed bytes

Run `make hol-installed021` to reconstruct five further
[HOL4 contracts](../../hol4/installed/Contracts.sml). The
[manifest](../../migration/installed-021.json) pins the exact theory fragments,
upstream models and observations. The arithmetic input consists of the
addressed instruction bytes from lines 55–72 and 74–91 of
`migration/rv64-memory.tsv`, counting the header. The first three goals use sparse images. Each covers
58 bytes at offsets [0,6) and [10,62). The gap is unconstrained.

* `installed_function` quantifies over both operations, arbitrary stable
  memory, execute permissions and registers meeting the frame premises.
  It establishes the 7/14/18-step outcomes above and the named preserved
  registers. Instruction and data reads use one little-endian byte memory.
  A fetch checks each consumed byte. The next PC comes from execution.
* `installed_wrong_count` needs only the image and wrong argument count.
  It stops before fetching offset 6. It needs no readable frame.
* `installed_witness` constructs a model for every second operand and
  return word with x18 set to 28. Synthetic data slots at 0 and 24
  witness satisfiability. This says nothing about OS page mappings.

* `count_transfer` uses the [full block premise](../../hol4/installed/Jump.sml)
  and adds one JAL with destination register x0. For either operation and
  every wrong count, the next PC after three instructions is 0x661c2.
  The result has x6 = 2, x0 = 0 and preserves all other input registers.
  A draft preserving arbitrary x0 failed for x0 = 1 and x12 = 0. A
  regression control retains that counterexample. The corrected statement
  still quantifies over every input register function.
* `block_witness` shows both 62-byte installation premises are satisfiable.

The [independent review](../../migration/installed-021.json) covers the
local predicate and its dependencies. The proof uses 36 sparse fetch rewrites and two jump rewrites
derived from the installation premise. It does not take the trace's
instruction values or successor PCs as additional hypotheses. Address
arithmetic is modular. Memory, execute permissions and the instruction
view stay coherent and stable throughout. No interference or additional
traps are modeled. The instruction subset still needs architectural
validation. Neither slow handlers nor the return destination are fetched.

The [complete block capture](../../migration/rv64-blocks.tsv) separately
records the 62 bytes from entry through the return instruction. Run the
same capture command with `--blocks` before the ELF argument to reproduce
it. Both runs agreed byte for byte. The probe reads each whole block
before each of 18 instructions and at the return site. Each block was
identical at all 19 stops in its run. The [two block controls](../../hol4/installed/Blocks.sml)
check the projection from each observed block to the full installation
premise under a supplied executable mapping. The four bytes at offset 6
are included even though the observed count was two and skipped them.
Equal samples do not exclude writes between stops.

Nine other ground checks include missing bytes, denied execution, odd PC,
unsupported length, byte order and changed code. In a separate mutation
run, changing the first add instruction from bytes 09 43 to 0d 43
after input staging left the wrong-count proof with a false subgoal.
No altered sample enters the evidence inventory.

### Wrong-count destination identity

The [pointer observations](../../migration/rv64-arity.tsv) come from
two matching `--arity` runs of the same pinned capture command. At all
38 stops the debugger read x9 = 0x55d61000. Little-endian pointer reads
through VM.program (+0x130), Program.jit (+0xf0) and Jit.arity (+0x10)
gave 0x9dd71040, 0x55d58020 and 0x661c2 respectively. This uses the
register mapping for VMR in jit.c:29 and the RISC-V SLJIT register map.
The [JAL model](../../hol4/installed/Jump.sml) follows the
[RISC-V base integer specification](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
for PC-relative offsets, with 64-bit addresses and 16-bit alignment.

The debugger also read 24 stub bytes at that pointer. The call word
0xdaabf0ef at 0x661d6 targets 0x25780, the low PC of h_arity_error in
the locked ELF's debug information. Inspect the structure members and
subprogram with `dwarfdump --debug-info "$RV64_ELF"`. These are
empirical identifications. The first three installed goals have no JAL requirement. The additional
full-block goals cover only the JAL with destination register zero.
The successful add and subtract samples
never executed the wrong-count path. Neither the target function nor
the unwind behavior is verified by the jump theorem.

### Path witnesses

`Entry021-review-paths` asks whether each operation admits a model state
for each of seven cases. An arity mismatch bypasses the frame reads.
For a valid frame, the left tag, right tag or both tags can fail. With
two tagged operands, the signed result can exceed the upper limit, fall
below the lower limit or fit. Each witness must satisfy the corresponding
execution contract and have x0 set to zero.

HOL4 evaluates fourteen concrete positive controls and four negative
controls. These use synthetic register files and a memory overlay on the
sampled argument slot. They establish ground examples only. The separate quantified
path witness now has a HOL4 proof. A separate runtime argument must explain which
of these inputs can occur in production.

## Runtime models

The [runtime theory](../../hol4/buriRuntime021Script.sml) supplies 19 proved
statements in nine review packets. Each row gives the suffix of an
`Entry021-review-` package. The [manifest](../../migration/entry-v021.json)
pins source blobs under `src/runtime` at the locked release. HOL4 checks
the proofs and concrete controls. Correspondence to the C
implementation and its compiled bytes remains open.

| Packet | Source | What to check |
|---|---|---|
| tags | value.h 9–62 | Low bits, pointer classification and aligned address round trips |
| object-headers | value.h 64–98 | Four type bits, shared flag and truncation to 56 size bits |
| sizes | value.h 100–141 | Byte rounding, minimum two words, known sizes and unsupported types |
| layout | value.h 45–141 | Agreement between tag and copy models and between header and size models |
| allocation | heap.c 1207–1217 | Stress, fast bump, slow result and failure cursors |
| roots | heap.c 619–626 and vm.h 16–36, 399 | C slot addresses, growth, fatal failure and active prefix after pop |
| copy | heap.c 677–690 and vm.h 303–306 | Immediate, program, large object, forwarding hit and copy dispatch |
| closure | objects.c 86–99 | Compile stub, rooted code, relocated captures, failure and untouched memory |
| exception | objects.c 15–26, 154–166 | Pair and exception layouts, relocated slot values and allocation failure |

These models assume 64-bit addresses and size_t, eight-byte words and
lossless pointer conversions. Address arithmetic alone cannot establish
pointer provenance, lifetime, writable capacity or exclusive access.
The copy model observes a memory snapshot and abstracts helper returns.
It leaves marking, transitive copying, alias preservation and reclamation open.

The root stack stores slot addresses. Its abstract array preserves the active
prefix on successful growth. Failure to grow is fatal. Applying the abstract
push to C requires a representable byte count, including after a zero-length
pop. At a full capacity of 2^60 slots, doubling and multiplying by eight
would wrap to zero. A control checks the arithmetic boundary. The separate
`roots_growth_boundary` obligation characterizes when the next push fits.
Reachability of such a capacity is unknown.

### Allocation and relocation

On the locked non-Windows target, vm.h 416–421 selects collection for
the slow path. The allocator assumes sufficient writable space on success.
Collection can relocate roots and reset limits before reporting failure
(heap.c 901–992, 1000–1084). The failure result therefore retains the
post-helper cursors. Pair and exception constructors consume updated slot
values. Establishing the relocation relation on both outcomes remains open.

The closure constructor roots code and reads captures after allocation.
The two loader calls (loader.c 288, 450) have no captures. The tracking
call (track.h 102–127) relies on a program-space procedure remaining stable
(heap.c 667–684). Movable captures require a stable array and collector-visible
slots. The generated closure path (jit.c 4384–4413) needs its own frame-home,
stack-map and restart argument. These are source observations.

## Review of the 42 local statements

The [per-goal review ledger](../../migration/entry-v021-reviews.json)
records the source locations, scope and remaining gaps for each packet.
The 41 model-consistent assessments and one flagged issue are agent
observations. Use the [scoped replay](scoped-proofs.md) for local proof results.

The issue concerns `inline_alloc_failure`. The local model omits allocator
effects. On failure, `stop_tracking` returns before publishing a replacement
list or explicitly removing tracking (track.h 60–83). However, allocation
can first trigger collection. Native sweeping can retire a dead body and
unlink its patches (heap.c 983–984 and jit.c 4782–4815). The original
model equality must stay intact. Production correspondence needs a
separate account of which sites survive collection. An actual reachable
execution exhibiting this combination remains unconfirmed.

The [supplemental sweep model](../../hol4/buriJitSweep021Script.sml)
projects sites by native owner. It assumes stable distinct owner ids and
takes the exact retirement list as input. Five ground checks cover both
paths without allocation, failure without retirement, colliding linked and
detached sites with a shared owner, and the difference from the original
projection. The original 42 terms and their review dispositions remain
unchanged. Production refinement still requires deriving retirement from
actual forwarding and liveness, relating relocated identities and showing
that the modeled states are reachable.

### Independent instruction decoding

`make hol-l3-021` replays the five installed-byte results and then builds
the [HOL4 L3 decoder comparison](../../migration/ISA.md). It covers all
38 instruction sites across the two arithmetic blocks under the existing
installation premise. Agreement concerns decoding. [Body simulations](../../migration/ISA.md#body-simulation) connect each
successful arithmetic step to L3 under the bare-state assumptions.

The same replay also executes the arity jump at offset 6 in L3. For
either block, the L3 instruction function changes only the current
processor's pending fetch, scheduling 0x661c2. This step uses Búri's
byte fetch and assumes the processor is already at the jump.

### Committing the arity branch

The [L3 Next proof](../../migration/ISA.md#from-a-scheduled-branch-to-the-next-pc)
derives PC 0x661c2 and the full resulting state. It covers both a conditional
step given matching fetch and a bare-mode step that derives fetch agreement
from memory. Both blocks have bare-mode witnesses. Connecting virtual memory
to installed production code remains open.

### Reaching the arity branch

[Arity guard proofs](../../migration/ISA.md#arity-guard-from-entry)
start at either function entry in bare RV64 with the six modeled interrupt
sources masked, zero mailbox, no pending transfer and matching installed
memory. Two L3 steps reach the arithmetic body for x12 equal to 2.
For all other counts a third step reaches 0x661c2. The witness permits
every input register assignment with architectural x0 fixed to zero.
The theorem applies to the Next function even if the done flag is set.
Execution at the destination and reachability from startup remain open.

### Arithmetic paths from entry

The [composed L3 proof](../../migration/ISA.md#arithmetic-paths) covers
both installed functions from entry to the slow boundary or the return
transfer. The two-argument frame supplies an aligned x8, an operand and
a return word. Five results cover path membership, execution within the
block, direct register outcomes, witnesses for all input and return
words, and the counterexample for slot 2.

### Continuation observations

Run the existing memory capture command with `--slow` to reproduce
[the continuation samples](../../migration/rv64-slow.tsv). Two runs
matched byte for byte. Each covers 19 stops per function on the successful
arithmetic path. At each stop the probe reads the 32-byte frame at x8
and the 192 bytes starting at function offset 62. It also compares the
original instruction and memory trace, the 62-byte blocks and the arity
pointer observations with their pins. No slow-path instruction was
executed by these runs.

Both sampled frames have x8 equal to 0x5dd71188 and contain return word
0x8b658, first operand 0x1c at offset 16 and second operand 8 at offset
24. At entry x18 agrees with the first operand. At return x18 holds
0x24 for addition and 0x14 for subtraction. The frame bytes remain
unchanged in those samples.

The first instruction at the slow boundary, 08 68 in memory order,
reloads x10 from x8 + 16. The earlier two-argument `frame021` predicate
only requires reads at x8 and x8 + 24. Extending the arithmetic proof
through this reload requires a further relation between the frame and
the original x18, with a justification from the production calling
convention. Preserve the existing weaker premises for the prefix theorem.
The continuation samples are evidence for selecting the next obligations.
They establish no production frame invariant.

### Entry cache proof obligations

The [reload theorem](../../migration/ISA.md#slow-operand-reloads) needs
slot 2 to agree with x18 for these two-argument entries. Scope that
requirement to edges which actually use this cached argument. At offsets
62 and 64 we need aligned x8 and both operand reads. We cannot carry the
entry value of x12 through the OR at offset 14.

Use the following source locations in the unmodified v0.21
`src/runtime/jit.c`. Overlay line offsets differ. Bind independent proof
packets to the exact compiled source and bytes before claiming correspondence.
The register map is in `vendor/sljit/sljit_src/sljitNativeRISCV_common.c`
at lines 187–189.

| Entry edge | Obligation still open |
|---|---|
| Nested and C calls, 4924–4957 and 4689–4701 | Relate the argument copy to slot 2 and the adapter load for positive arity. Zero arguments bypass that load. |
| Ordinary compiled call, 1912–1938 | Account for home spills and the FP change. Justify omission of the load when the slot is already cached. |
| Tail call, 1959–2010 | Cover argument copies, direct and patched self calls, redefinition fallback, and the conditional reload before the final spill. |
| Compilation, 4617–4652 and 4727–4735 | Show the post-collection FP and argument window agree with the reloaded count and first argument. |
| Growth and loops, 4121–4146 and 4287–4342 | Track restoration from a register home separately from restoration from frame memory. |
| Omitted stores, 1554–1597 and 1642–1644 | Prove an omitted write cannot leave an argument slot stale on a relevant outgoing edge. |

The code permits stale cache values outside the relevant edges. A global
invariant requiring x18 to equal slot 2 at every PC would even exclude
the successful returns in the observed trace.

### Primitive stub capture

Reproduce the observations with the same locked guest, libraries and
QEMU directory as the arithmetic trace.

```sh
python3 scripts/capture-rv64-memory.py --primitive "$RV64_ELF" "$SHEN_JIT_REPO/lib" "$QEMU_DIR" > _build/primitive.tsv
cmp _build/primitive.tsv migration/rv64-primitive.tsv
python3 scripts/rv64-call-bytes.py "$RV64_ELF" > _build/call-bytes.json
cmp _build/call-bytes.json migration/rv64-call-bytes.json
```

Two independent guest launches reproduced the same 38 rows. The debugger
follows x9 to the program and JIT as in the arity capture. The primitive
pointer at JIT + 0x20 is 0x66196. Each row records 22 bytes there and
eight bytes at arithmetic entry + 254. These are memory reads on the
successful paths. The sampled 18-step paths did not take the overflow branch
or execute the stub. The HOL4 projections check the first ten stub bytes for the
call and the remaining twelve for the return, with synthetic execute
permission. The execution theorem separately
requires installation and separation.

The ELF extractor checks the locked binary digest and uses function
symbols and file-backed executable load segments. It records 62 bytes at
0x1da40 for `sj_primitive` and 8190 at 0x1da80 for `run_primitive`.
These are inputs to the next proofs. `src/runtime/prims.c` at line 2268
sets `nargs_active`, calls `run_primitive`, then clears the field before
return. A [conditional return proof](../../migration/ISA.md#conditional-helper-return)
covers the last twelve ELF bytes of `sj_primitive` and the return stub.
The [ordinary continuation](../../migration/ISA.md#ordinary-caller-return)
also reaches the masked caller address under explicit premises.
The [prologue](../../migration/ISA.md#primitive-prologue) separately
reaches 0x1da80. The [49-step composition](../../migration/ISA.md#overflow-to-the-runtime-body)
carries installation from the initial arithmetic entry through the eight
stores on tagged overflow. Separate [frame and selector results](../../migration/ISA.md#runtime-frame-and-selector)
cover the start of `run_primitive`. The actual arithmetic handler, unwinding
and caller fetch remain open. See the [call boundary](../../migration/ISA.md#overflow-call-to-sj_primitive).

The [handler entry proof](../../migration/ISA.md#arithmetic-handler-entry)
now composes the conditional overflow path to step 69. It binds both
arithmetic slots to 0x1dc34. The count of distinct destinations remains
a static observation. The proof stops before fetching the handler.

The [integer path](../../migration/ISA.md#integer-path) continues through
the first eight instructions of this handler under additional installed
byte conditions. The tagged overflow path reaches 0x1f146 at step 77.

The [runtime arithmetic proof](../../migration/ISA.md#runtime-range-check)
continues to 0x1f752. This covers the overflow branch decision. Raising
an exception, unwinding and the caller's observation remain open.

The [exception call](../../migration/ISA.md#error-argument-boundary)
reaches raise_with at 0x1c500 with the locked NUL-terminated message.
The next steps depend on the VM handler count and the last handler's
frame offset. The call alone establishes no exception state.
