# RV64GC model selection for Búri

This is an evidence note for G4 in
[`docs/SHEN-MACHINE-CODE.md`](../docs/SHEN-MACHINE-CODE.md). It records
reusable material and its boundaries. The [arithmetic path proof](#arithmetic-paths)
is conditional on two installed blocks and a bare RV64 state. General
production execution remains open.

## Target inventory

Búri's current v0.21 build script pins Shen/JIT commit
`264d552e81bbd81e7005620435379cd84c62cadd` and invokes Zig 0.13.0 with
`-target riscv64-linux-musl -mcpu=baseline_rv64`. The executable is run with
QEMU RV64 and RVV disabled. The fallback emitter stores its 16-byte Shen
vectors in scalar frame slots, so the current code path does not require RVV
instructions. It does require the exact scalar instruction inventory emitted
by the compiler, floating-point instructions used by the runtime, byte and
word loads and stores, branches, calls, atomics if the runtime uses them,
instruction fetch after code publication, and the actual ABI and linker
layout.

[Static disassembly](rv64-static.txt) is bound to the locked ELF hash.
Run `scripts/rv64-inventory PATH_TO_ELF` with Ubuntu binutils 2.42.
The ELF declares RVC and a double-float ABI. The listing contains
16-bit compressed instructions, atomic operations and double arithmetic.
Each row counts an encoding width in bits and mnemonic. Disassembly alone
does not establish reachability, decoding correctness, or the inventory of
instructions dynamically generated after launch. Include all reachable
runtime and generated instructions when deriving the required ISA.
Record the extension, privilege, memory width and alignment for each.
Reject any unmodeled instruction at validation.

## Candidate A — CakeML's HOL4 RISC-V backend

Evidence snapshot

* CakeML repository: <https://github.com/CakeML/cakeml>
* inspected commit `7babc3d091ea644e651f0b3835c7a2d336ac306c`
* HOL4 RISC-V compiler files are under `compiler/backend/riscv` and
  `compiler/encoders/riscv`
* the target theory imports `riscv_step` and defines `riscv_state`,
  `NextRISCV`, an encoder, and byte ordering
* `riscv_targetProofScript.sml` proves the encoder's instruction-step
  correspondence and has useful memory and alignment lemmas
* `riscv_configProofScript.sml` instantiates CakeML's backend correctness
  theorem for its RISC-V configuration

This is the best immediate HOL4 starting point. It already has a native HOL4
state and step relation, an encoder correctness proof and a compiler
configuration proof. We should reuse definitions and lemmas through an
explicit adapter, preserving their source commit and theorem dependencies.

Boundaries

* CakeML's target theory documents an RV64I configuration with virtual memory
  disabled. Its encoder uses fixed four-byte instructions. This is not yet a
  proof of RV64GC, compressed instructions, atomics, floating point, or any
  Shen runtime operation.
* The CakeML backend proves CakeML compiler output. It does not prove
  Shen-JIT's C implementation, SLJIT lowering, dynamic code installation,
  writable/executable arena discipline, garbage collector or Shen ABI.
* The model's process and runtime assumptions are not automatically suitable
  for Shen. We need a separate loader, memory map, runtime and code-publication
  relation.

Recommended use

1. Import or vendor an auditable, namespaced copy of the required CakeML HOL4
   theories with the exact commit recorded in the toolchain lock.
2. Prove a Búri adapter from emitted ELF bytes to CakeML's instruction-memory
   representation.
3. Cover every possible emitted instruction as well as static code.
4. Reuse encoder and step lemmas where their premises match. Do not treat
   CakeML's compiler theorem as a Shen theorem.

## Candidate B — official Sail RISC-V

Evidence snapshot

* repository: <https://github.com/riscv/sail-riscv>
* inspected commit `63268e3e764eba0fb5b2ae508a1ef15f25d35b33`
* the model is adopted by RISC-V International and specifies encodings,
  decoders and instruction semantics
* the current model lists RV32/RV64 I, M, A, F, D, C and V, among many
  additional extensions
* it has configurable RV64 state, memory maps, privilege settings and
  extension enables
* current documented proof extraction targets Isabelle, Rocq and Lean. This
  checkout has no generated HOL4 theory

Sail is the strongest source for ISA coverage and specification alignment.
It can provide an independent executable oracle and a path to a formal model
whose configuration matches the final ELF. The model's configuration must
disable every extension outside the Búri target and state the memory and
privilege assumptions explicitly.

Boundaries

* The official current Sail tree does not directly provide HOL4 terms. A
  Sail-to-HOL4 bridge would itself require review and proof of translation,
  or the Sail semantics would remain an external oracle.
* Generated C or Lean execution is test evidence. It is not a HOL4 theorem.
* Sail's configurable machine and operating-system model is much broader than
  Búri's user-space process. It does not supply Shen heap, JIT, GC or ABI
  refinement.

An older Sail RISC-V fork documented generated HOL4 files, but it is not the
current official model and its coverage is described as RV32/64 IMAC. It can
serve as historical input for comparison. It must not be imported as current
RV64GC evidence without a pinned commit, coverage report and independent
comparison against the official model.

## Selection

Use CakeML's HOL4 model as the proof-kernel base for the first Búri machine
fragment. Use official Sail at the same time as an independent decoder and
execution oracle. Require compressed, floating-point and atomic semantics
for the current target. If the required
extensions exceed the CakeML model, generate a narrowly scoped adapter from
Sail and prove each added instruction's decoder and step correspondence in
HOL4. Keep the Sail executable outside the acceptance kernel.

This gives the following trust boundary

```text
ELF bytes -> bounded decoder -> HOL4 RV state/step -> Búri simulation theorem
                  ^                 ^
             Sail cross-check   CakeML HOL4 lemmas
```

The cross-check must include positive instruction examples and negative
decoding cases. A mismatch is a blocker, not an opportunity to adjust the
Shen theorem.

## G4 work queue

1. Capture the final executable's opcode and ELF attribute inventory twice
   from clean builds. Resolve the `RV64GC` versus scalar-only label.
2. Build CakeML's RISC-V theories in the pinned HOL4 environment and record
   exact imported theories and successful checks.
3. Define a namespaced Búri machine state and byte-memory adapter. Prove
   decode agreement for every captured instruction.
4. Produce a Sail configuration with matching XLEN, extensions, memory map,
   privilege and alignment assumptions. Run differential step tests.
5. Extend the HOL4 model for missing required instructions and prove each
   extension's step theorem. Keep unsupported encodings rejected.
6. Connect entry state, stack, heap, loader and code arena to the Búri runtime
   relation. This is where the RWX arena and instruction-cache protocol enter
   the proof.
7. Hand the resulting `RV64Step`, `Decode`, `LoaderRel` and `AbiRel`
   signatures to the native-backend and runtime owners for independent review.

Until these gates pass, QEMU and Sail runs remain empirical evidence and the
machine-code correctness status remains `UNKNOWN`.

## Reproducibility records

The external snapshots used for this note are kept outside the Búri source
tree during research. The eventual toolchain lock must record repository URL,
commit, HOL4 version, Sail version, generated artifact hashes and the exact
configuration file. No generated model or external binary should be accepted
by path alone.

## v0.21 primitive records and image boundary

Run `make check-stage0-primitives RV64_ELF=path/to/shen-jit STAGE0_CAPTURE=path/to/trace`
with the pinned repository available at `SHEN_JIT_REPO` (default `../shen-jit`).
The capture directory is the output of `ports/shen-jit/v021/trace-stage0.sh`.
Use `make hol-rv64-primitives` for just the executable and appended image.

The ELF has 149 records. The version 8 loader uses the index of
`PRIM_RAISE_COND` as an exclusive bound. Its checksum covers the first
147 names, excluding `raise-cond` and `shen-jit.field`. HOL4 evaluates
the little-endian record fields and the 64-bit rolling checksum against
the pinned slices. Including either excluded name, including both, and
reversing the order fail the checksum probes on this input.

The byte extraction, address mapping, C layout, name list and individual
XXH3 values are external inputs. The host helper uses the release's
vendored header. No theorem about XXH3, executable loading or dispatch
follows. The stage-0 reader separately counts symbolic instructions across
all 25 files and their nested code. Of 41,518 primitive uses, 1,386 refer to
moved names and 338 to names absent from the old table. This leaves the
actual encoded operands, reachability and runtime transitions to verify.

### Image extent checks

The `image_layout` and `image_extents` definitions model the size checks
in v0.21 `src/runtime/image.c` through the last check before
`vm_semispace_for`. They use natural numbers for the nonnegative fields
under successful I/O, RV64 word sizes and an intact 120-byte header.
`image_prefix` separately checks the header magic, version, word size,
primitive count and checksum. Byte extraction and the choice of the
32-byte build ID slice at file offset 315784 are outside HOL4.

For the pinned ELF the trailer selects 1,365,612 bytes starting at file
offset 5,858,280. The computed program and heap offsets within that image
are 70,560 and 1,012,032. The loader has 65,740 bytes left for slot data
before the trailer. These ground calculations leave allocation, decoding,
relocation, validation of references and operational behavior open.

### Slot streams

Run `make hol-rv64-slots` with the same ELF. The scanner consumes all
16,435 little-endian 32-bit units from the three slot tables. It checks
monotone ranges, slot limits, terminators, full-width escapes, pointer
tags and space bounds in stream order. It specializes the three space
sizes and table counts to the header checked above. The external byte
reader splits words and chunks. HOL4 evaluates each chunk with the
previous result as its initial state and requires the final state Done.
The harness tests an incomplete escape, overlap, extra input, a malformed
terminator and out-of-bounds offsets. A partial state at EOF is rejected.

This is a sequence of ground checks. It does not construct the relocated
values, establish that pointers refer to live objects, or verify the C
implementation of read_slots. It does not prove that slot validation
suffices for safe execution.

## HOL4 L3 decoding of installed arithmetic blocks

Run `make hol-l3-021` to rebuild the installed model and K14's generated
RISC-V theory from the three source files pinned in `l3-sources.json`.
The build trusts the selected HOL4 distribution and standard theories.
It does not regenerate the 2020 model from L3 or resolve its unspecified
values. Sail comparison and full ISA refinement remain open.

For either fixed entry address and every memory and execute mask satisfying
`fullBlock021`, the HOL4 theorem `checked_decode_blocks` walks exactly
19 instructions and lands at byte 62. The low two bits select the decoder
and advance the cursor. The projection checks register operands, immediate
values and instruction kind after compressed expansion. JAL x0 is compared
by destination. Each block includes the four-byte arity jump at offset 6.
The walk traverses both sides of branches in address order. It establishes
neither reachability nor a trace of one execution.

The statement digest and review scope are in `l3-021.json`. Independent
review covered the adapter and both partitions. Negative controls reverse
the SLTU operands and shift the jump destination by two bytes.

## Executing the arity jump

The same replay builds `checked_jal_execution`. Given either installed block
and any L3 state at offset 6, the bytes fetched by Búri decode to JAL x0.
L3's `dfn'JAL` schedules a branch to 0x661c2 in the current processor's
NextFetch slot. Equality of the entire resulting state fixes all other
fields, including PC and registers. The premise does not connect Búri
memory to the L3 memory system. Establishing that connection, executing
the preceding count check, committing the new PC and executing the stub
are separate obligations.

## From a scheduled branch to the next PC

Three further results in `hol4/l3/next` use K14's generated HOL theory.
They concern a single step at offset 6 of each block. Both addresses are
two bytes past a four-byte boundary. The HOL `Fetch` definition checks bit
zero for alignment. This proof does not qualify a standalone L3 simulator.

* `checked_jal_next` assumes a successful fetch of the same instruction,
  PC at the selected site before and after fetch, and zero host mailbox
  after clearing logs. It proves exact equality of the resulting L3 state
  to `jalRetireL3021` and PC equal to 0x661c2. The specification schedules
  the branch, checks timers, uses the state returned by the interrupt check,
  retires the instruction, clears NextFetch, writes PC and ticks the clock.
  The model selects the scheduled branch for every interrupt result here.
* `checked_bare_jal` derives the matching fetch, post-fetch PC and same
  step conclusion from bare translation, zero host mailbox, the selected
  PC, full executable block and agreement on every defined Búri memory
  byte. L3 reads the word from MEM8. The execute mask belongs to Búri.
* `checked_bare_witness` constructs a satisfying state for each block.
  This rules out an empty domain. It does not show that the production
  process reaches the state.

The bare-mode result does not cover page tables, cache coherence, access
control, the preceding guard, or the handler. To extend the proof to
another memory regime, derive the fetch premises of `checked_jal_next`
for that regime. Replay the L3 results with `make hol-l3-021`.

## Arity guard from entry

The five `L3Arity021` theorems use the same full installed blocks.
They require bare RV64, zero host mailbox, no pending control transfer,
agreement on every defined byte and masking of the six interrupt sources
tested by this revision of L3. The mask constrains enable bits. Timer
updates can still set pending bits. Other processors, CSRs and logs are
outside the host frame unless a statement explicitly constrains them.

| Checked result | Conclusion under those premises |
| --- | --- |
| entry_li | One Next sets x6 to 2, preserves other general registers and advances two bytes. |
| entry_beq | At offset 2, comparing arbitrary x12 and x6 advances to offset 10 on equality or offset 6 otherwise. |
| arity_pair | From entry, two steps select the offset by comparing all 64 bits of x12 to 2. The post-state preserves the register and memory relation. |
| arity_wrong | For every other argument count, three Next steps from entry reach PC 0x661c2. |
| arity_witness | Each operation and every input register assignment admit an initial state. Architectural x0 always reads zero. |

The first two instructions and the jump are fetched from L3 memory.
Only the named frame fields are preserved by the pair. The third step's
conclusion in `arity_wrong` concerns PC. These five proofs do not establish
the arithmetic body, execution at the stub, page permissions, interrupt
handling in general, or the production runtime's installation invariant.

## Body simulation

The 16 statements in `hol4/l3/body/Contracts.sml` cover the remaining
32 instruction sites. They quantify over both installed blocks, every
matching bare state and every successful one-step byte-model result.
Each conclusion relates the entire general register file and PC to the
result of L3 Next, reestablishes the bare-state relation, and preserves
the named host fields. The six interrupt masks, zero mailbox, RV64 base
and memory agreement are the same as in the arity guard.

The two loads require a successful aligned eight-byte read. HOL4 derives
the L3 memory word using all eight bytes, then proves the register write.
Búri rejects missing and misaligned reads. L3 has total memory and can
read unaligned data. No fault or reverse simulation claim follows.
The final jump clears bit zero of x6. It makes no claim about the fetch
at the resulting address.

The following path argument shows that the byte model succeeds and visits
only covered sites for the required number of steps. The checker retains UNKNOWN for full ISA refinement.

## Arithmetic paths

`make hol-l3-021` rebuilds the installed model, K14 L3 theory and all
seven Búri L3 theories. The [manifest](l3-021.json) binds statements,
reviewed definitions and proof sources. It records a local review decision,
without external signatures. The replay checks each serialized conclusion
and rejects open assumptions and unexpected theorem tags.

`checked_arithmetic_path` quantifies over both functions, matching
memories, executable masks, register assignments, operand and return
words, and L3 states. In addition to the arity guard premises it requires
x12 equal to 2 and x8 aligned to eight bytes. The byte map must supply
the second operand at x8 + 24 and return word at x8. The first operand
is x18. Addresses and operands here are 64-bit words.

| Condition in evaluation order | L3 Next steps from entry | Proven exit |
|---|---:|---|
| Either operand has a nonzero low two-bit tag | 7 | PC at entry + 62, x18 and x11 hold the operands |
| Both tags zero and signed sum or difference outside signed 64-bit range | 14 | Same slow exit and operand registers |
| Both tags zero and result fits | 18 | x10 and x18 hold the exact signed result with zero tag, PC equals the return word with bit 0 cleared |

The arithmetic uses signed interpretations of the **tagged words**.
`checked_body_covered` establishes that the 5, 12 or 16 remaining steps
after the guard all succeed at covered sites. Induction transfers each
step to L3. The path theorem relates the final state to the deterministic
byte run used by `byteFunction021`, including its preserved registers.
The host frame preserves processor ID, memory, done flag, exit-code map
and host mailbox. It permits bookkeeping changes such as cycle advances.

`checked_path_witness` constructs a non-halted initial state for either
operation, any two input words and any return word. This synthetic frame
has x8 equal to zero. No caller fetch is required. For example, with
both operands zero a return word of entry + 63 produces the same final
PC as the slow exit. Distinguish the paths by their input conditions
and step counts.

The proof ends before execution at either destination. The byte snapshots
come from the locked build. No theorem yet shows that the production JIT
always emits, installs or reaches those bytes, or that its runtime satisfies
the required frame and memory relation. General virtual memory, hardware
and bootstrap qualification remain open.

### Direct architectural outcome

`checked_register_outcome` spells out the three cases using the L3 PC
and GPR selectors at literal step counts 7, 14 and 18. Its conclusion
does not call the step-count selector or the byte interpreter. This
additional check matters because two paths can have the same final PC.
No first-visit property is asserted.

### Frame counterexample

`checked_frame_gap` strengthens the witness for every operand pair,
operation and return word. It constructs a non-halted bare state and a
partial byte map where the byte and eight-byte read at x8 + 16 are
both absent, despite satisfying every arithmetic entry premise.
The [continuation observations](../docs/shen-jit/dispatch.md#continuation-observations)
show why that slot matters. This counterexample concerns the sufficiency
of the model premises. It establishes neither an L3 fault nor a production
defect. L3 MEM8 remains total. The observed production frames had the
expected slot contents.

The CI job `hol4-arithmetic` restores the locked Nix input on Ubuntu
and runs `make hol-l3-021` without proof search. Its log and manifests
identify the platform and proof inputs. The workflow definition alone
does not establish a passing hosted run.

## Slow operand reloads

`L3Reload021` adds five conditional results. Replaying the theory checks
that the two prefixes in the continuation samples satisfy the six-byte
instruction predicates when execute permissions are supplied. The sampled
trace does not traverse the slow path.

| Theorem | Property |
|---|---|
| reload_x | Offset 62 loads slot 2 into x10. |
| reload_y | Offset 64 loads slot 3 into x6. |
| reload_pair | The two instructions preserve the other registers, host frame and bare-state relation. |
| reload_path | From entry, a tag miss takes 9 steps or a tagged overflow takes 16 steps to offset 68. Both leave x10 equal to the original x18 and x6 equal to the second operand. |
| reload_witness | Both blocks admit non-halted starting states satisfying the stronger premises for arbitrary operand and return words. |

`reload_path` explicitly adds the slot-2 equality and installation of six
continuation bytes to the original entry premises. The continuation uses
`reloadSlots021` instead of assuming the entry argument count again. At
offset 14 the OR instruction overwrites x12. The proof uses preservation
of x8 and x18 across the slow exits. Cache coherence from the production caller
and execution of the primitive handler remain open.

## Slow dispatch

The five L3Retag021 results use the same masked bare-mode L3 model.
The capture check projects the first 18 continuation bytes from all
38 observations. Neither sampled run took this path. The theorem assumes
the bytes are present and executable in the same memory as the frame.

| Result | Scope |
| --- | --- |
| retag_or | At +68, x10 becomes the bitwise OR of x10 and x6. |
| retag_mask | At +72, x5 receives the two low bits of x10. |
| retag_branch | At +76, zero x5 selects +216, otherwise +80. |
| retag_path | From entry with the reload premises and the next twelve installed bytes, a tag miss reaches +80 in 12 steps. Two tagged integers with an out-of-range result reach +216 in 19. The path preserves the host frame and gives x10, x5 and x6 explicitly. |
| retag_witness | Both blocks admit non-halted initial states for arbitrary operand and return words under these premises. |

The branch tests only tags. The earlier arithmetic path supplies the
overflow condition. Neither destination is fetched. Compose further
steps using the per-instruction bare-state conclusions, since the
direct path theorem exports only register, PC and host observations.

## Publication stores

The four L3Store021 results each start at one captured instruction in
either arithmetic block. Each requires aligned x9, bare-mode state and
the bytes for that instruction installed and executable. The capture
check reads those bytes from all 38 observations. These runs did not
take the overflow branch.

| Result | Offset | Source | Destination | Next offset |
| --- | ---: | --- | --- | ---: |
| store_frame | 216 | x8 | x9 + 16 | 218 |
| store_top | 222 | x13 | x9 + 24 | 224 |
| store_first | 228 | x1 | x9 + 56 | 232 |
| store_second | 236 | x1 | x9 + 64 | 240 |

Each proof equates the entire post-step L3 memory to an eight-byte
little-endian update. The partial map gains the same bytes. Registers,
processor ID, completion flag, exit code and L3 reservations are preserved.
This reservation result describes K14 L3 only. Memory writes may overlap
code or frame slots. No claim here establishes writable VM ownership,
reachability from entry or the intended values in x13 and x1.

For composition, protect subsequent instruction bytes from earlier
stores. Protect both input slots at x8 + 16 and x8 + 24 from the frame
and top writes, then protect the second input from the first argument
write. Derive x13 from the intervening ADDI and x1 from each intervening
load. Establish the primitive selector, return address and transfer
separately. The composition below supplies these steps under explicit layout premises.

## Publication registers and transfer

L3Publish021 covers the seven non-store steps. Each theorem assumes
its instruction bytes remain present and executable at the current PC.
The two loads require aligned x8 and an eight-byte read in the current
map. All seven preserve the host frame, including total memory.

| Result | Offset | Effect | Next offset or address |
| --- | ---: | --- | --- |
| compute_top | 218 | x13 receives x8 + 40 | +222 |
| read_first | 224 | x1 receives the word at x8 + 16 | +228 |
| read_second | 232 | x1 receives the word at x8 + 24 | +236 |
| selector | 240 | x11 receives 0 for addition or 1 for subtraction | +242 |
| link_pc | 242 | x18 receives the current PC | +246 |
| link_add | 246 | x18 increases by 12 | +250 |
| primitive_jump | 250 | JAL to the common target with destination register x0 | 0x66196 |

The two link steps would produce entry + 254 in sequence. The captured
continuation ends at +253. The proof of the jump stops before fetching
the target. The eleven individual steps leave reachability, alias
protection, composition, handler execution and return open.

## Composed overflow transfer

The five results below use the same pinned bare-mode K14 L3 model. The
layout requires aligned x8 and x9. Each eight-byte VM write must be
disjoint from **all** bytes at entry offsets 216 through 253 and both
operand slots at x8 + 16 through x8 + 31. The separation predicate uses
64-bit modular subtraction, including for writes crossing address zero.

| Result | Scope |
| --- | --- |
| L3Transfer021.preserve_inputs | An isolated eight-byte write preserves the publication code and both operand reads. |
| L3Transfer021.primitive_transfer | From +216, 11 steps reach 0x66196. The two maps reflect exactly the four stores in order. The final bare-state relation fixes the entire architectural register file. |
| L3Transfer021.transfer_witness | For both operations and arbitrary operand words there is a non-halted state satisfying the local premises at +216. |
| L3Overflow021.overflow_transfer | From arithmetic entry with two tagged operands and a signed result outside the representable range, 30 steps reach 0x66196. |
| L3Overflow021.overflow_witness | For each operation and every return word, some operands and a non-halted initial state satisfy the overflow premises. |

The entry proof composes 14 arithmetic steps, two reloads, three tag
instructions and 11 publication steps. It assumes the full block,
frame, reload, retag and publication bytes, slot 2 equal to the cached
first argument and the layout above. The VM receives x8 at +16, x8 + 40
at +24 and both original operands at +56 and +64. The post-state has
x1 equal to the second operand, unchanged x8 and x9, x11 selecting the
operation, x13 equal to the new top and x18 equal to entry + 254.

These premises do not protect the return slot, other code or unrelated
VM fields from overlap. They do not imply production reachability,
write permission, valid heap state or execution of the target or
return continuation. The 30-step result stops before fetching 0x66196.

## Overflow call to sj_primitive

The [capture procedure](../docs/shen-jit/dispatch.md#primitive-stub-capture)
binds a ten-byte prefix to 38 empirical observations. The address of
`sj_primitive` comes from the locked ELF symbol table. Only the jump and
its preceding steps are proved here. The entry address alone does not
establish that the callee bytes are loaded or executed.

| Result | Scope |
| --- | --- |
| L3Stub021.stub_call | From 0x66196, copy x9 to x10, store x19 at x9 and jump to 0x1da40 with link 0x661a0 in x1. |
| L3Stub021.stub_witness | The stub premises admit non-halted initial states with arbitrary x19, selector and x18 link. |
| L3Call021.overflow_heap | The first 30 instructions preserve the original x19. |
| L3Call021.overflow_call | The composed 33 steps establish PC, x1, x8, x9, x10, x11, x13, x18, x19, exact memory updates, a bare-state relation and selected host fields at the target. |
| L3Call021.call_witness | For each operation and return word there exists a non-halted entry state satisfying the combined premises, with some overflowing operands. |

The 33-step theorem assumes the 30-step entry conditions and ten installed
stub bytes. It requires that the writes at x9 plus offsets 0, 16, 24, 56
and 64 leave those bytes intact. It uses the same aligned, masked
bare-mode L3 model. The fifth write may overlap the earlier code or
frame. No theorem here guarantees a valid VM object, ABI, heap, OS
mapping, return path or exception handling. The observed addresses are
specific to these blocks and this executable.

## Conditional helper return

The return proof starts **after** the unproved call to `run_primitive`.
It does not connect the earlier 33-step theorem to a returned result.
The ELF projection checks bytes at 0x1da72 through 0x1da7d against
the pinned 62-byte `sj_primitive` extraction. The generated-code
projection checks the last twelve bytes of the stub observed at 0x66196.
Both projection checks use synthetic execute permission. The theorems
require installed bytes and the same masked, bare-mode L3 conditions.

| Result | Scope |
| --- | --- |
| L3Epilogue021.clear_count | SW clears exactly four bytes at x8 + 968. Both memory maps preserve all other bytes, including the upper four of the containing doubleword. |
| L3Epilogue021.restore_frame | Four steps restore x1 and x8 from sp + 8 and sp, advance sp by 16 and clear bit zero of the saved return address on transfer. |
| L3Epilogue021.primitive_return | All five instructions preserve x10, saved slots and epilogue code while applying the four-byte update. |
| L3Epilogue021.return_witness | Arbitrary saved x8, return word and result admit a non-halted starting state. |
| L3Resume021.resume_stub | From 0x661a0, load x19 from x9, set x6 to 26 and branch to 0x66182 on equality with x10. Otherwise the fourth instruction jumps through x18 with bit zero cleared. |
| L3Resume021.resume_witness | Arbitrary heap pointer, result and link admit a non-halted starting state. |
| L3Rejoin021.return_dispatch | From 0x1da72 the cleared case reaches 0x66182 in eight steps. All other results reach the selected arithmetic entry + 254 in nine. |
| L3Rejoin021.dispatch_witness | Both entries admit these premises for arbitrary saved x8, heap pointer and result, including the cleared sentinel. |

The composed statement assumes x8 and x9 hold the same aligned VM
address, an eight-byte aligned stack, saved link 0x661a0, a saved x8,
a readable heap pointer and x18 equal to the selected entry + 254.
The clear must miss the saved slots and both instruction ranges. The
eight-byte alignment on the VM field is stronger than the four-byte
store alone needs. The proof does not establish platform ABI compliance,
VM validity, helper reachability, collection correctness, instruction
fetch at the branch destinations or the semantics of unwinding.

## Ordinary caller return

For either arithmetic block, L3Exit021.save_result and exit_steps split
the six instructions of L3Exit021.caller_return. At entry + 254 the code
stores x10 at fp + 32 and reloads it into x18. The jump at +260 goes
back to +54, which copies x18 to x10. The final load reads x6 from fp
and the indirect jump clears bit zero of that word.

L3Finish021.ordinary_return starts at 0x1da72 with x10 distinct from 26.
After 15 steps the PC is the masked caller address, x2 has advanced by
16, x8 holds fp, x9 is unchanged, x10 and x18 hold the result and x19
holds the reloaded heap pointer. Both memory maps reflect the four-byte
clear followed by the eight-byte result store.

In addition to the dispatch premises, the theorem requires installed
exit instructions, an aligned frame with a readable return word, and
separation of the clear from the exit instructions and return word.
The result store must miss the exit instructions. This permits aliasing
with previously consumed data, so the final memory equation alone gives
no persistent VM invariant. The exit_witness and ordinary_witness results
show satisfiability. They do not show reachability from the 33-step call.
Execution from 0x1da40 through the helper body, write permissions,
unwinding and fetching the caller's next instruction remain open.

## Helper stack

L3CallStack021.overflow_sp and call_sp preserve x2 through the 30-step
transfer and 33-step call respectively. The call_stack theorem transfers
the initial separation and alignment conditions to the helper entry,
where x10 now holds the VM pointer. Its witness covers both arithmetic
blocks and any caller return word. This says nothing about installation
of the six bytes at 0x1da40 after the preceding VM writes.

L3Stack021.primitive_stack assumes those bytes are installed and the
original stack pointer is eight-byte aligned. In three steps x2 decreases
by 16, x1 is stored at the new x2 + 8 and x8 at the new x2. At 0x1da46
the two slots satisfy the return proof's frame predicate. Both memory
maps preserve executable bytes, the first 972 VM bytes, five guest frame
slots, the primitive table and both helper functions under explicit
modular separation. The stack_witness permits any selector and link
with the epilogue installed. These witnesses are separate. Neither
establishes production stack availability, ABI compliance or a reachable
state with every required code and data installation.

## Primitive prologue

L3Prologue021.primitive_prologue starts at 0x1da40 and ends at 0x1da80
with x1 set to 0x1da72. Under prologueEntry021, x10 is restored to the
VM pointer, x11 retains the selector and the saved pair survives.

| Unsigned x11 | Selector instructions | Count written at VM + 968 | Total steps |
| --- | ---: | --- | ---: |
| 0 through 148 | 9 | Low four bytes at 0x60590 + 16 × x11 | 16 |
| 149 or greater | 4 | Zero without a table read | 11 |

L3Selector021.selector_lookup covers arbitrary 32-bit fields with sign
extension. Its arithmetic specialization uses the installed table to
derive count two for either operation. The separate out-of-range theorem
requires no table premise. The combined prologue assumes the full arity
table on both paths. HOL4 checks its 149 fields against the pinned
2,384-byte projection in `rv64-primitive-table.hex`. Re-extract with
`scripts/rv64-primitives.py` and the locked checkout and ELF using
`--check`. Pointer and padding bytes carry no arity semantics.

L3Enter021.primitive_enter composes the four-byte store, VM argument
move and transfer. The prologue theorem records the exact two saves
followed by this store. Its witness permits every selector and link.
This result assumes installed instructions and separation of live data.
The 33-step call theorem alone does not imply those assumptions.

## Overflow to the runtime body

L3Bridge021.helper_install carries the assumed code and arity table
through the five VM stores in the 33-step call. L3Bridge021.overflow_run
adds the 16 steps of the in-range prologue. Starting at either captured
arithmetic entry on tagged overflow, the post-state has PC 0x1da80,
x1 = 0x1da72, x2 decreased by 16, x8 = x9 = x10 equal to the original
VM pointer, x11 equal to zero for addition or one for subtraction and
x18 pointing to the chosen block + 254. The two saved words contain
the original guest frame pointer and the link 0x661a0. The last store
publishes count two. The theorem gives both memory maps after all eight
writes and preserves marked executable bytes, the guest frame prefix,
table region and helper ranges under the explicit separation premises.

The installation predicate covers the 50 prologue bytes, the 12 epilogue
bytes, all 149 arity fields and a parameterized 8,190-byte function body.
The witness admits either operation, every caller return word and every
image of that length. The separate Literal.sml controls instantiate the
execution theorem and witness with the locked bytes at file offset 0xda80,
re-generalize the operation and check the exact conclusions and assumptions.
These two instances add no independent theorem count. No instruction at
0x1da80 has executed at this boundary. The theorem assumes initial
installation and does not establish permissions, a valid ABI stack or
the stronger layout needed for the next 176-byte frame.

Recreate the next data input with
`python3 scripts/rv64-call-bytes.py --dispatch-table ELF` and compare
with `migration/rv64-run-table.json`. The 596 bytes at 0x5d5a0 are a
static projection. Reading them as 149 signed little-endian offsets
from that address gives 92 distinct destinations. Slots zero and one
both point to 0x1dc34. Table preservation, the actual loads and control
transfer still require proofs.

## Runtime frame and selector

L3Operands021.run_operands reads the heap pointer, guest frame, frame
end and both tagged operands at VM offsets 0, 16, 24, 56 and 64 after
49 steps. This holds for the partial model memory and the actual L3 byte
map. The stability lemma requires later memory to agree on the defined
bytes in the first 72 bytes of the VM, with modular address arithmetic.

L3RunStack021.run_stack covers eight instructions from 0x1da80. The
stack pointer decreases by 176 and keeps its low four bits. The model
requires eight-byte alignment and separation from the live ranges.
Seven saves put x1, x8, x9, x18, x19, x20 and x21 at offsets 168, 160,
152, 144, 136, 128 and 120 from the new base. The outer pair survives.
The separate run_limit step at 0x1da90 sets x12 to 148.

L3RunSelector021 starts at 0x1da94 with x12 = 148. For unsigned x11
at least 149, run_reject reaches 0x1eb1a in two steps. Otherwise
run_lookup takes six steps to 0x1daac and puts the sign-extended 32-bit
word from 0x5d5a0 + 4 × x11 in x14. It works for both positions in an
aligned doubleword and requires only the selected field. These statements
do not supply the field value, prove the argument loads or execute a
handler. Each of the three local models has a witness.

## Arithmetic handler entry

The following local HOL4 results share the masked bare RV64 model.
Run `make hol-l3-021` to reconstruct them.

* L3RunLive021.table_live and run_frame require the installed runtime
  prefix, a 596-byte table at 0x5d5a0 and separation from the writes.
  The table survives the first 49 steps and the seven additional saves.
  At step 58 the PC is 0x1da94 and the stack pointer is down 192 bytes.
* L3RunTable021.table_lookup derives each valid field from the table.
  L3RunTransfer021.run_transfer executes five steps from 0x1daac.
  It reads the VM operands in order, keeps the unmasked target in x13
  and clears bit zero for the jump. L3RunDispatch021.dispatch_table
  includes the preceding six steps for any unsigned selector below 149.
  Larger selectors are covered separately by run_reject.
* For selectors 0 and 1, arithmetic_slots gives the signed displacement
  0xfffc0694 from the first eight table bytes. overflow_dispatch composes
  the arithmetic overflow path through step 69. The original words are
  in x12 and x21, the saved outer frame and VM fields survive, and the
  PC is 0x1dc34. No instruction at that address has executed yet.

The checker specializes run_frame and overflow_dispatch and their
witnesses to all 8190 function bytes and all 596 table bytes. HOL4
evaluates the witness premises on those literals, establishing existence
for each operation and return word. This does not establish that the
production loader creates such a state or that every operand pair
overflows. The binary extraction remains a separate evidence boundary.

## Integer path

L3RunTags021 checks the two low bits of x12 and x21. A first miss
reaches 0x1dc3a after two instructions. A second miss reaches 0x1dc5e
after four. For two tagged integers the fourth instruction reaches
0x1eb56. L3RunOpClass021 sign-extends the low 32 bits of x11 into x14
and compares with 3. Both arithmetic selectors reach 0x1edd2, where
L3RunIntegerBranch021 tests x13.

L3RunIntegerEntry021.overflow_integer derives these branch choices from
the original overflow premises. It uses 28 more bytes in the same
installed function and reaches 0x1f146 at step 77. The VM operands,
saved outer frame, dispatch table and function image survive. The
witness requires the specified bytes, lengths and prefixes, and covers
either selector and any caller return word. The theorem ends before
untagging or computing the runtime result.

## Runtime range check

L3RunUntag021 shifts both signed words right by two. L3RunOpRoute021
proves all four selector destinations under x11 = 2. L3RunOpCalc021
computes the sum or difference and reaches 0x1f746. L3RunRange021
adds 2^61 modulo 2^64 and tests the top two bits using a logical shift.

L3RunValue021 proves that for operands with two zero tag bits the
shift is exact. The sum or difference after shifting fits a signed
64-bit word. The biased test accepts exactly when the original tagged
sum or difference fits. Both outcomes have witnesses for each operation.

L3RunOverflowExit021.integer_result composes the local instructions
from 0x1f146. The overflow_exit theorem starts at the installed block
under the earlier overflow conditions plus 44 further installed bytes.
It reaches 0x1f752 in 90 steps for subtraction and 91 for addition.
Four times the signed value in x8 equals the mathematical difference or
sum of the original tagged words. The nonzero x11 excludes the in-range
branch. The proof stops before preparing the exception arguments.

RuntimeSites.sml instantiates HOL4 list-index theorems for blocks of 64
bytes. Every skipped block is justified by an equality in HOL4. The
literal witness check requires the complete premise to reduce to true.
A changed byte at function offset 4949 made this check fail in a local
mutation experiment. This tests the checker and adds no execution claim.

### Error argument boundary

L3RunExitSetup021 starts at 0x1f752. In the locked ELF, address 0x5940a
maps to file offset 0x4940a and contains the 16 ASCII bytes of
`integer overflow` followed by NUL. The value 26 is the cleared-value
sentinel passed in x12. Treating 26 as a byte count would include part
of the adjacent string. See the locked source in `src/runtime/value.h`
and `src/runtime/prims.c` (raise_with, sj_raise_value, sj_raise and the
integer arithmetic branch). Run the static extraction with
`python3 scripts/rv64-call-bytes.py --overflow-message LOCKED_ELF`
and compare the result with `migration/rv64-overflow-message.json`.

L3RunExitSetup021 proves the five individual instructions and their
composition. The standalone ADDI subtracts 840 from the incoming x11.
Only after AUIPC supplies 0x59752 does this yield 0x5940a.
L3RunExitCall021 proves the two-instruction call reaches 0x1c500
with x1 = 0x1f768.

L3RunRaiseEntry021.overflow_raise reaches this address after 97 steps
for subtraction or 98 for addition. It gives the VM pointer in x10,
the message pointer in x11, the cleared sentinel in x12 and true in
x13. The scaled signed result in x8 and the protected message bytes
survive. Its entry predicate requires the bytes to belong to the model's
protected set ex. This is stronger than requiring the message to be
readable. A joint witness installs the message alongside the runtime
image and dispatch table for both operations and arbitrary return words.
The separate literal check compares the HOL4 message definition with
the bytes extracted from the pinned executable.

The proof ends before fetching the first instruction of raise_with.
It leaves the handler stack, quiet branch, root registration, collection,
trace capture, exception construction, return and unwinding open.

### Handler inputs

The three local packets use the 278 bytes of raise_with, starting
at 0x1c500. Reproduce the static projection with
`python3 scripts/rv64-raise.py LOCKED_ELF`. The address and extent
come from ELF symbol 18652. The extractor checks the complete binary
digest before mapping the extent through its executable load segment.

The pinned executable's DWARF gives VM.handlers at byte 96 and
VM.nhandlers at byte 104. Handler occupies 16 bytes with fp_offset
at offset zero. Compare `src/runtime/vm.h` lines 145–146 and 255–261
and `quiet_handler` in `src/runtime/prims.c` at the locked revision.
The low bit of the last frame offset is the quiet flag. This layout
information guides statement review. It does not establish any
runtime values or that the last handler can safely be read.

## Exception frame and root call

At 0x1c500, `L3RaiseFrame021.raise_frame` takes ten RV64 steps to
0x1c514. It allocates 48 bytes on the stack and writes five eight-byte
slots. The proof identifies the resulting memory, reads back the saved
link, x8, x9, x18 and x12, and preserves memory outside the 40 written
bytes. It assumes an aligned stack, executable bytes outside the writes
and a separate aligned count field at VM+104. The witness admits every
64-bit count, including zero. It does not establish a valid handler array.

Independently, `L3RaiseRoot021.raise_root` runs four instructions from
0x1c528 to 0x110c0. It passes x8 as the VM pointer and sp+8 as the
address of the saved value, with link 0x1c534. Its witness admits every
VM pointer and saved word. Reaching the entry of vm_root leaves the
actual root registration and collector invariant open.

Both results assume the specified instruction bytes and masked bare
execution. Joining the two paths requires the handler branch and
preservation of its code across the prologue. Joining the preceding
overflow theorem also requires a compatible incoming stack and VM layout.

## Handler installation

`L3RaiseInstallPacket021.locked_projection_slices` identifies 20, 20 and
12 bytes at offsets 0, 20 and 40 of the 278-byte raise_with extent.
The checker reconstructs equality of the entire HOL4 byte list with the
locked projection. A one-bit mutation of the last byte failed this check.
`locked_install_implies_components` requires all 278 bytes present and
executable. A concrete memory map satisfies this premise. A separate
counterexample installs 278 zero bytes and fails the code predicates.
Neither memory map establishes loader reachability.

From 0x1c514, the empty branch takes one step without reading the array.
For a nonzero count the eight-step theorem assumes readable bytes at
VM+96 and at the last handler, with the stated arithmetic bounds and
separation. Bit zero of the byte selects 0x1c606 when set and 0x1c528
otherwise. A witness permits all 256 byte values. The model does not
derive allocation bounds or prove this handler is live.

`L3RaiseEmptyCall021.raise_empty_call` joins the ten frame steps, empty
branch and four call steps. It proves the code survives all five stores
and preserves memory from step ten through step fifteen. The joint witness
uses a saved argument of 0x1234. It is independent of the overflow call,
whose argument is 26. The universal statement leaves that argument free.

## Root registration packets

`python3 scripts/rv64-raise.py LOCKED_ELF --symbol vm_root` extracts
symbol 117144 at 0x110c0 (148 bytes). Compare `src/runtime/heap.c`
function vm_root and `src/runtime/vm.h` lines 183–184 at the locked commit.
The array stores addresses of live C slots. The checked call passes the
address of the saved value. Its lifetime across collection remains open.

Use `python3 scripts/l3-work.py --wave NEW_DIR --prefix vm-root-` for
up to ten ready packets. This filter preserves dependency checks and
keeps unrelated outstanding work in the queue. The fast path requires a
valid buffer with spare capacity. The complete claim also needs growth,
reallocation, failure handling and the collector invariant.

## Local root instructions

The 17 additional results include instruction theorems and witnesses.
Each region starts at its own masked bare state with the named code bytes
installed. The ranges below exclude the last address.

| RV64 range | Local conclusion |
| --- | --- |
| 0x110c0–0x110cc | Six steps allocate 32 stack bytes and save x1, x8, x9 and x18. The theorem identifies both memory maps and reads back all four words. |
| 0x110cc–0x110d8 | Three aligned reads recover count, capacity and buffer from VM+320, VM+328 and VM+312. Their values are otherwise arbitrary. |
| 0x110d8–0x110e2 | Three steps increment the count modulo 2⁶⁴, save the slot address and branch on unsigned capacity. |
| 0x110f0–0x110fc | Three steps pass the buffer and eight times x9 modulo 2⁶⁴ to realloc at 0x4e1ee, with link 0x110fc. |
| 0x110fc and 0x1110c | Each compressed branch checks x10 for zero. Both null outcomes select 0x1112a. Nonzero selects 0x110fe and 0x1110e respectively. |
| 0x1111e–0x1112a | Four independent saved words restore registers, sp advances 32 bytes and the jump clears bit zero of the saved link. |

Count zero with capacity 2⁶³ distinguishes the unsigned branch from
signed comparison. This is a local machine-state witness. A reachable
buffer requires separate allocation and size bounds. In particular,
the word-level count increment alone cannot justify a capacity check
in natural-number arithmetic.

The queue separates the twelve-step prefix, joint code image, actual
publication, fast path and complete call. A successful call must preserve
earlier live slots even when growth moves the buffer. The abort and
fprintf segments require their own environmental contracts.

### Composing root registration

The 33 further results include witnesses. They have different starting
states and cannot be counted as one execution.

* The protected-memory lemmas carry selected known bytes to the overflow
  callee. The joint witness supplies a compatible initial state for each
  operation and return word given an image and jump table satisfying the
  prefix, length and call-site conditions. Its memory predicate includes
  addresses from 65536 upward and the eight count bytes at 360–367. This
  predicate records model agreement and says nothing about OS permissions.
  After 97 subtraction steps or 98 addition steps, the empty-handler path
  takes another 15 to vm_root. At entry, x11 is the original stack pointer
  minus 232 and an eight-byte read from actual model memory there yields
  26. The witness does not supply vm_root installation or execute its body.
* The installed 148-byte vm_root image implies all local region predicates,
  including the previously remaining regions (`L3VmRootImageAll021`). The
  prefix takes twelve steps to the capacity decision, with witnesses for spare
  capacity and equality. This is conditional on the image-installation
  predicate and does not establish whole-system reachability or qualification.
* Starting at 0x110e8, the growth theorem reaches 0x110f0 after 3n steps.
  The caller must supply a positive n such that the first sufficient
  capacity is cap × 2^(n−1) and all doublings through n fit in a word.
  Deriving these conditions and safe allocation sizes remains open.
* The four-step resume result begins after the external call. The two
  fatal-path segments reach fprintf and abort separately. None establishes
  the external effects or the memory returned by realloc.
* Starting at 0x1110e, five instructions publish the buffer, count and
  new slot. Under the live layout premises every other slot retains its
  prior bytes. This does not yet connect the published address to a live
  caller variable or prove that a collector visits it.

The queue tracks full image coverage and resource bounds separately.
Both are prerequisites for the complete vm_root theorem.

### VM root resource loop evidence boundary

The local conditional packet `L3VmRootResources021` contains 13 checked HOL4 goals about the resource loop, including finite safe iteration, the `1 <= n <= 64` bound under its explicit non-wrap premises, initialization, and zero-capacity/overflow boundary cases. Its three proof fragments build over `L3VmRootGrowth021`; conclusion bodies are pinned to the approved `buriL3VmRootResources021.terms` artifact (SHA-256 `ceb8e2349b0e08856cf6ed833ef36233badc634a747f4f538aeea3480ff01ca5`). These results do not establish that reachable callers satisfy the safe-input premise or that allocation byte sizes remain in range.

### VM root caller arithmetic evidence boundary

`L3VmRootCallerBounds021.vm_root_caller_full_implies_equality` is local conditional. Its exact registered statement is in `hol4/l3/vmrootcallerbounds/Contracts.sml` (SHA-256 `b5350ded1b8829f36ac11d26dad98dfa5dccaab02ab2f088239e9b3fd61def7e`) and its conclusion body is registered in `migration/l3-021.json` (SHA-256 `ae238b4aed34db141f79f3958644eb0371f6b36164ad09ff039e88d013e3c5dd`): for natural `count`, `cap` and `target`, assume `count <= cap`, `target = count + 1`, `target < 2^64` and `cap < target`; conclude `count = cap` and `target = cap + 1`. For example, `count = cap = 3` and `target = 4` satisfy the premises. This identifies the arithmetic case where the incremented count exceeds a full capacity.

The same registered source proves `16 * cap < 2^64` exactly when `cap < 2^60`; its boundary goals show that `cap = 2^60 - 1` is below the limit while `cap = 2^60` reaches it. These are arithmetic facts about explicit premises, not evidence that reachable runtime state satisfies them or that the allocator receives this byte-size bound. Caller reachability, allocation-size justification and exhaustion behavior remain UNKNOWN under `vm-root-reachable-resource`; full vm_root qualification also remains open.


### VM root full-image local implication

`L3VmRootImageAll021.vm_root_install_implies_all` establishes the local implication from the explicit installed-image premise to all vm_root region code predicates for the exact 148-byte image. Its conclusion body is pinned against the approved artifact at SHA-256 `8b3823f6bf7710495c5674adf08621d2605708d8260898dd25f9a61d9822d798`. The sibling shape, witness, and joint-satisfiability goals are recorded as checked model goals; the queue boundary is specifically the install-implies-all theorem. This does not prove caller reachability, full-system execution, or whole-system qualification.

The queue separates these local results from the remaining runtime obligations:

- `vm-root-caller-bounds` is local conditional for `L3VmRootCallerBounds021.vm_root_caller_full_implies_equality`, under the explicit arithmetic premises above.
- `vm-root-reachable-resource` is UNKNOWN and must derive those premises from reachable VM state, including allocation byte-size bounds and exhaustion behavior.
- `overflow-root-handoff` is UNKNOWN and must join both overflow paths to one compatible state and witness carrying the actual memory map, registers, stack layout, installed image and value argument 26.
- `root-slot-lifetime` is UNKNOWN and must establish the actual aligned saved value pointer, preservation through growth and relocation, collector visibility, and unregistering before unwind.

`raise-effects` depends on the shared handoff, slot lifetime and reachable resource gates. These obligations are not discharged by the local installation implication or resource-loop arithmetic.

### From a full root array to the allocator

The growth-call results cover execution through allocator entry. The
discipline results are conditional arithmetic theorems. The reference is Shen-JIT `264d552e81bbd81e7005620435379cd84c62cadd`,
`src/runtime/heap.c` lines 619–625 and `src/runtime/vm.h` lines 19–35.

| Packet | HOL4 term set SHA-256 | Scope |
| --- | --- | --- |
| `vm-root-growth-args` | `eaf95144d6ae5d8030c7262fdd5a15756751c0bdadff27e420009740729a8ca8` | Five goals including entry witnesses and execution from 0x110e2 to 0x4e1ee |
| `vm-root-resource-discipline` | `3e8f7bafd59e2c0606c2a02dcc55b0f862e53e571007634adc5a0ae554510bab` | Eight arithmetic obligations for pushes, pops, callback restoration and boundary cases |

The execution goals require both code regions installed. For a positive full
capacity c below 2^60, the ten-step path passes 16c bytes in x11.
The selected capacity is 2c in x9. The loop has already doubled x14 again
to 4c. Starting from zero instead takes eight steps with x9 = 64, x14 = 128
and x11 = 512. Each path ends at allocator entry.

To preserve capacity below 2^60 after a successful doubling, one sufficient
condition is that successful requests are smaller than 2^63 bytes. The source
does not check this bound. At full capacity 2^59 the request is exactly 2^63
bytes. If successful, the new capacity would be 2^60. If that array were
later filled, the following growth request would wrap to zero in 64 bits.
This arithmetic example makes no claim that the state is reachable.

Closing `vm-root-reachable-resource` still requires evidence for initialization,
the actual allocator and exhaustion path, valid backing storage, and each
caller's count and floor discipline. In particular, `vm.h` line 399 subtracts
an arbitrary count. In `ffi.c` lines 1108–1117, argument pushes precede a
foreign callback and the VM then restores the saved floor and count. The
arithmetic restoration goal assumes the current capacity has not decreased.
The foreign call contract must justify that assumption and preservation of
the live slots.

### Allocator provenance and return paths

The [RV64 builder](../ports/shen-jit/v021/build-rv64.sh) uses Zig 0.13.0
as a C cross-compiler targeting `riscv64-linux-musl`. It builds a patched
Shen-JIT v0.21 runtime, then appends the image produced under QEMU. The
upstream revision alone does not identify this executable. The builder
checks the Zig archive digest on download. If Zig already exists under
`/opt`, that step is skipped.

Run `make check-rv64-allocator RV64_ELF=/path/to/shen-jit` to compare the
[allocator symbol record](rv64-allocator.json) and the separate
[errno helper record](rv64-errno.json) with the retained ELF.
Its SHA-256 is `7756feec9110d103e0c5eff7630148c85be5c3fac4d72d3052f5082d226dcb1b`.
Both records bind complete symbol bytes and executable load mappings.

| Symbol | Virtual address | File offset | Bytes |
| --- | --- | --- | ---: |
| `realloc` | 0x4e1ee | 0x3e1ee | 8 |
| `__libc_realloc` | 0x4e1f6 | 0x3e1f6 | 896 |
| `__libc_malloc_impl` | 0x4d64e | 0x3d64e | 734 |
| `__errno_location` | 0x4caa6 | 0x3caa6 | 8 |

The disassembly of both oversized-request paths shows a call to
`__errno_location`. Its three instructions copy the thread pointer to
x10, subtract 164 and return. The caller stores 12 through the returned
pointer. This observation identifies the four bytes that need a writable
mapping separate from the saved stack and executable code. The byte
checks leave execution, memory preservation and return behavior open.

For statement review, the two unsigned size comparisons below use the
little-endian instruction words from the locked symbols. HOL4 L3
`Decode` returns the register numbers and a signed displacement in
halfwords. The taken case of `dfn'BLTU_def` sign-extends the displacement
and shifts it left by one before adding it to the instruction PC.

| PC | Word | L3 operands | Taken PC | Fallthrough PC |
| --- | --- | --- | --- | --- |
| 0x4e212 | 0x02c5e063 | x11, x12, 16 | 0x4e232 | 0x4e216 |
| 0x4d664 | 0x02b56263 | x10, x11, 18 | 0x4d688 | 0x4d668 |

The second displacement is 36 bytes. Each entry-to-branch proof must
also establish the register values and instruction availability after
the stack stores. `hostFrameL3021` requires unchanged memory, so a prefix
that saves registers needs an explicit updated memory map and separate
equalities for the preserved host fields.

The guard packet now proves execution from 0x4e1f6 to 0x4e212 in
14 steps and checks the next comparison step. The growth packet composes
ten argument steps, two forwarding steps, the prefix and the comparison.
For positive capacity under the resource invariant the request fits in
64 bits. The accepted branch implies the prospective push invariant.
The null-input path reaches malloc. A separate malloc packet checks
the 11-step entry prefix and comparison under its own entry conditions.
It proves the exact seven saves for both partial and total memory and
includes 512-byte and threshold-equality witnesses. Future work must
establish preservation of the root slots, the caller frame and callee-saved
registers for all permitted returns, including in-place and moving growth.

The two continuation packets begin at 0x110fc. The non-null path reloads
the count and stores the capacity before publication. The null path reaches
the diagnostic call. Neither continuation establishes that the allocator
returns, that the stream is valid or that the failure path terminates.
