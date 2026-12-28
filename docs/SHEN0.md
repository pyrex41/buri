# Shen/0 Verification Track (`shen-jit` v0.23)

Búri’s `hol4/shen0/` track provides direct HOL4 K14 verification of `shen-jit` `v0.23`’s self-hosted Shen/0 runtime (`src/runtime/core/value.shen0`) and ARM64 machine-code encoder (`tools/shen0/lib/encode-arm.shen0`, plus `arm-imm19`/`arm-imm26` from `tools/shen0/lib/branch.shen0`).

## Why Shen/0 simplifies the proof stack

The earlier [v0.21 track](SHEN-JIT.md) had to bridge a C runtime, SLJIT, and compiled RV64GC machine code. In `v0.23`, the runtime and JIT compiler are written directly in Shen/0 — a small, typed, first-order 64-bit word language with explicit integer shifts (`shr` logical, `i64.shr` arithmetic), wrapping addition (`wrap+`), enums, layouts, and `jump-table` dispatch. That eliminates C undefined behavior and SLJIT translation from the value/GC-layout proof boundary and lets HOL4 K14 parse and verify the exact runtime definitions and ARM64 instruction encodings directly over `word32`/`word64`.

## Lockfile and replay command

The upstream release and `value.shen0` digest are pinned in [ports/shen-jit/v023.lock.json](../ports/shen-jit/v023.lock.json) (`v0.23`, commit `558276765525a32867c28a8a8127adfd7a13a1ca`, kernel `43.9`).

Source SHA-256 digests verified against `origin/main`:

- `src/runtime/core/value.shen0`: `541b3fa32d0e8fa83b20038f65e2f72c51d586140ee8e09cd95e0a01c49cc814`
- `tools/shen0/lib/encode-arm.shen0`: `92ba651ca15c96485b1f6d8ffa7f76c0bc8da8a1d7b45e71cc4ce89390468d46`
- `tools/shen0/lib/branch.shen0`: `8669e15d87fe4bc9ec817b86dd668085a847eb0bfe9418af057209a2d1fb582e`

With HOL4 K14 installed (`scripts/bootstrap-hol4`, or via `HOL4_ROOT`), run:

```sh
make check-shen0
```

This compiles all ten theories (`buriShen0CoreTheory`, `buriShen0ParseTheory`, `buriShen0ValueTheory`, `buriA64Theory`, `buriShen0EncodeArmTheory`, `buriShen0MemTheory`, `buriShen0HeapTheory`, `buriShen0BytecodeTheory`, `buriShen0Arm64JitTheory`, `AnvilArm64ValTheory`) with `Holmake` and runs [audit_shen0.sml](../hol4/shen0/audit_shen0.sml), loading every theory inside exception handling and verifying exact conclusion `aconv`, empty hypotheses, no free variables, disk/empty tags, and zero axioms across all ten theories.

## Verified theorems

| Theory | Theorem(s) | Statement |
| --- | --- | --- |
| [buriShen0Core](../hol4/shen0/buriShen0CoreScript.sml) | `s0_eval_mono` | Fuel monotonicity for the 64-bit word/expression big-step evaluator (including `S0JumpTable` and `S0Ashr`). |
| [buriShen0Parse](../hol4/shen0/buriShen0ParseScript.sml) | `s0_skip_brace_len`, `s0_read_ident_len`, `s0_read_digits_len`, `s0_skip_comment_len`, `s0_parse_prog_empty`, `s0_parse_sexps_all_empty`, `s0_tokenize_skip_comment_nl`, `s0_resolve_const_found` | Pure HOL4 Shen/0 subset tokenizer (`\\` comments, `{...}` nested type annotations, `#enum.field` constants, integers, identifiers), S-expression parser, and AST lowering (`define`, bitwise ops, shifts, `wrap+`, `=`, n-ary `or`, `if`, `let`, `jump-table`/`one-of`/`_`, calls, constant-table resolution). |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `value_src_parses_to_value_prog` | `s0_parse_prog value_const_table value_src = SOME value_prog` on the exact verbatim lines 25–98 (2,309 bytes) of `v0.23` `src/runtime/core/value.shen0`. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `eval_tag`, `eval_ptr`, `eval_pointerp`, `eval_fixp`, `eval_fix`, `eval_fixval`, `eval_header`, `eval_headerp`, `eval_type`, `eval_size`, `eval_extent`, `eval_words`, `eval_first`, `eval_count` | Exact `s0_eval` correspondence between the `value.shen0` AST (`value_prog`) and closed-form HOL4 `word64` definitions for all 14 functions. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `fix_is_fix`, `fix_not_pointer`, `fix_not_header`, `fixval_fix`, `fix_fits_iff` | Fixnum disjointness, signed 62-bit round-trip (`vfixval (vfix n) = n`), and equivalence with `-2^61 ≤ n < 2^61`. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `header_is_header`, `header_not_pointer`, `header_not_fix`, `type_header`, `size_header`, `ptr_aligned`, `ptr_idem` | Header disjointness, field extraction (`t <+ 16w`, `n <+ (1w << 56)`), and `vptr` 8-byte alignment/idempotence. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `words_ge_2`, `managed_slots_in_bounds`, `pair_slots_in_bounds` | Cheney forwarding (`words ≥ 2`) and GC slot bounds (`first + count ≤+ words`) for managed object types `1..11` (`n <+ (1w << 55)`) and pair boundaries. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `header_shared_is_header`, `header_shared_not_pointer`, `header_shared_not_fix`, `type_header_shared`, `size_header_shared`, `words_ge_2_shared`, `managed_slots_in_bounds_shared` | Disjointness, field extraction, Cheney forwarding (`words ≥ 2`), and GC slot bounds extended to shared object headers (`vheader t n \|\| VM_SHARED`, bit 7 set). |
| [buriA64](../hol4/shen0/buriA64Script.sml) | `a64_read_xzr`, `a64_write_xzr` | Bit-accurate ARM64 (AArch64) instruction AST (`a64_instr`), `word32` decoder (`a64_decode`), and operational step semantics (`a64_step`) over 31 GPRs, `sp`, `pc`, NZCV flags, and byte-addressed memory. |
| [buriShen0EncodeArm](../hol4/shen0/buriShen0EncodeArmScript.sml) | `a64_decode_*` (10), `narrow_*` (5), `imm*_offset_exact` (3), `decode_*_n` (11) | Decode inversion lemmas, operand-range narrowing, exact sign-extended displacement recovery (`imm19`, `imm21`, `imm26`), and unconstrained narrow-word round-trip proofs. |
| [buriShen0EncodeArm](../hol4/shen0/buriShen0EncodeArmScript.sml) | `decode_enc_movz`, `decode_enc_movk`, `decode_enc_cset`, `decode_enc_stack_load`, `decode_enc_stack_load_second`, `decode_enc_stack_load_tag`, `decode_enc_stack_replace`, `decode_enc_stack_replace_second`, `decode_enc_adr`, `decode_enc_test_zero`, `decode_enc_jump`, `decode_enc_ret` | Exact round-trip decode proofs for `arm-movz`, `arm-movk`, `arm-cset`, all 5 `arm-stack` wrappers (`0w <= slot ∧ slot <= 2047w`), `arm-adr`, `arm-test-zero` (`cbz`/`cbnz`), `arm-jump` (`b`/`bl`), and `arm-ret` under the exact range and alignment guards of `encode-arm.shen0`. |
| [buriShen0EncodeArm](../hol4/shen0/buriShen0EncodeArmScript.sml) | `decode_enc_cmp`, `decode_enc_sdiv_temp`, `decode_enc_udiv_temp`, `decode_enc_msub`, `decode_enc_add`, `decode_enc_sub`, `decode_enc_mul`, `decode_enc_band`, `decode_enc_bor`, `decode_enc_bxor`, `decode_enc_shl`, `decode_enc_sar`, `decode_enc_shr`, `decode_enc_rotr`, `decode_enc_sdiv`, `decode_enc_udiv` | Exact 32-bit/64-bit (`w = 0w ∨ w = 1w`) round-trip decode proofs for all 16 `arm-sized` ALU encoders. |
| [buriShen0EncodeArm](../hol4/shen0/buriShen0EncodeArmScript.sml) | `step_enc_adr`, `step_enc_jump_b`, `step_enc_jump_bl`, `step_enc_ret` | Operational `a64_step` execution theorems recovering exact `s.pc + d` target addresses and link-register updates for encoded PC-relative/control instructions. |
| [buriShen0Mem](../hol4/shen0/buriShen0MemScript.sml) | `aligned8_*`, `aligned16_*`, `pair_no_wrap_*`, `non_overlapping_pair_disjoint`, `from_to_pair_disjoint`, `forward_fits_object`, `alloc_pair_*`, `forward_*`, `copy_pair_*` (22) | Word-addressed semispace heap model (`s0_heap`), 8/16-byte alignment & non-aliasing/no-wrap lemmas, Cheney forwarding width justified by `words_ge_2`, bump allocation, and pair copy/forward frame theorems. |
| [buriShen0Heap](../hol4/shen0/buriShen0HeapScript.sml) | `fix_fits_*`, `w2i_bounds_fix_fits`, `fix_eq_iff`, `imm_tags_disjoint`, `val_rel_in_*`, `val_rel_fixnum`, `stride16_disjoint`, `live_region_non_overlapping`, `s0_alloc_pair_inv`, `s0_copy_pair_inv`, `alloc_pair_preserves_val_rel*`, `forward_pair_preserves_val_rel*`, `gc_copy_root_preserves_val_rel`, `gc_copy_roots_preserves_val_rel` (34) | Inductive heap representation relation `val_rel_in`/`val_rel` (with `VM_FORWARD` indirection) connecting Shen/0 `word64` values to a self-contained pure subset (`kl_num`/`kl_val`) mirroring `buriKLValue`, signed 62-bit fixnum exactness, and allocation/forwarding/multi-root GC preservation proofs. |
| [buriShen0Bytecode](../hol4/shen0/buriShen0BytecodeScript.sml) | `bc_eval_mono`, `bc_mov_refines`, `bc_lit_fix_refines`, `bc_add_fix_refines`, `bc_sub_fix_refines`, `bc_mul_fix_refines`, `bc_mul_fix_refines_int`, `bc_cons_refines`, `bc_hd_refines`, `bc_tl_refines`, `bc_eq_refines`, `factor_fold_bc_refines`, `factor_expr_bc_refines`, `handle_frame_bc_refines` (14) | Register bytecode core (`bc_instr`, `bc_step`, `bc_eval`), per-instruction `val_rel`-preserving refinement theorems (with overflow guard on multiplication), and concrete end-to-end `kl_refines_bc` theorems for `(* 5 x)`, `(* a (+ b c))`, and `(hd v)`. |
| [buriShen0Arm64Jit](../hol4/shen0/buriShen0Arm64JitScript.sml) | `decode_a64_enc_*` (11), `vfix_*`/`movk64_build_word`/`aligned8_add_lt8_neq`/`a64_*_le_8`/`read_u64_write_u64*` (9), `n2w5_lt16_*`/`arm64_state_rel_update` (4), `arm64_mov_refines`, `arm64_lit_fix_refines`, `arm64_add_fix_refines`, `arm64_sub_fix_refines`, `arm64_mul_fix_refines`, `arm64_hd_refines`, `arm64_ret_refines` (7) | Word32 instruction-buffer executor (`a64_run_words`), little-endian 64-bit memory accessors (`read_u64`/`write_u64`), `arm64_state_rel` connecting `bc_state` to `a64_state` (`x0..x15`, aligned little-endian heap), and per-instruction/per-block ARM64 simulation theorems over exact `word32` encodings via `a64_decode` + `a64_step`. |
| [AnvilArm64Val](../hol4/shen0/AnvilArm64ValScript.sml) | `a64_run_step_nonret`, `a64_run_step_ret`, `n2w_4k_off`, `a64_run_words_from_trace`, `step_*` (9), `factor_fold_exec`, `factor_expr_exec`, `handle_frame_exec`, `factor_fold_arm64_refines`, `factor_expr_arm64_refines`, `handle_frame_arm64_refines` (19) | Concrete `word32 list` ARM64 machine-code sequences (`factor_fold_arm64_words`, `factor_expr_arm64_words`, `handle_frame_arm64_words`) and end-to-end native translation-validation theorems composing `a64_decode` + `a64_step` with `bc_eval`, `kl_eval`, and `val_rel` (returning results in `x0`). |

All 235 audited theorems (including the 6 `buriShen0ValBridge` audit checks) have zero `cheat`, zero `mk_thm`, zero `oracle`, and zero axioms.

## Native binary text extraction

[scripts/extract-arm64-code.py](../scripts/extract-arm64-code.py) is a stdlib-only Python 3 utility that parses ARM64 Mach-O (`__TEXT,__text`) or ELF64 AArch64 (`.text`) binaries/dylibs, emits JSON with `format`, `text_offset`, `text_size`, `word_count`, and `text_sha256`, and supports `--verify-sha256 EXPECTED` (exiting non-zero on any mismatch or bit flip), and supports `--symbol <c_name> --emit-sexp OUT.arm64.kl` to slice individual exported functions' exact `word32` instruction sequences from Mach-O `LC_SYMTAB` or ELF64 `.symtab`/`.dynsym`.

## Composed end-to-end metal theorem

[atlas/integration/AnvilMetalScript.sml](../atlas/integration/AnvilMetalScript.sml) composes Bridge 1 (`AnvilFactorTheory` over exact raw `spec.kl`/`residual.kl` bytes) and Bridge 2 (`AnvilArm64ValTheory` over exact `word32` ARM64 machine-code buffers `factor_fold_arm64_words` and `factor_expr_arm64_words`) into single closed HOL4 K14 theorems:

- `anvil_metal_factor_fold`: for every 62-bit signed `x : word64` under `fix_fits`, connects `a64_run_words 8 factor_fold_arm64_words st`, `x0 = vfix (5w * x)`, a single unified `buriKLValue$value` term `v` via `buri_val_rel h (st'.regs 0w) v` and `run1 spec "factor-fold" (w2i x) = SOME (VDone [] (Normal v))`, and `run1 residual "factor-fold" (w2i x)`.
- `anvil_metal_factor_expr`: for every 62-bit signed `a b c : word64` under `fix_fits`, connects `a64_run_words 8 factor_expr_arm64_words st`, `x0 = vfix (a * (b + c))`, a single unified `buriKLValue$value` term `v` via `buri_val_rel h (st'.regs 0w) v` and `run3 spec "factor-expr" (w2i a) (w2i b) (w2i c) = SOME (VDone [] (Normal v))`, and `run3 residual "factor-expr" (w2i a) (w2i b) (w2i c)`.

Replay and audit both theorems (plus optional binary `.text`/`__TEXT,__text` extraction and `.code.sha256` verification) with:

```sh
make anvil-prove-metal ANVIL_BUNDLE=DIR [BINARY=PATH]
```

[scripts/anvil-metal](../scripts/anvil-metal) runs `make check-shen0`, `scripts/anvil-hol`, optional `scripts/extract-arm64-code.py`, builds `AnvilFactorTheory` and `AnvilMetalTheory` against both `_build/anvil/base` and `hol4/shen0`, and runs [atlas/integration/anvil_metal_audit.sml](../atlas/integration/anvil_metal_audit.sml) checking exact `aconv`, empty hypotheses, no free variables, disk/empty tags, and zero axioms across all 16 theories including `buriShen0ValBridge` (`ANVIL_METAL_OK`).

## Scope

`hol4/shen0/` currently covers the pure Shen/0 expression/word core semantics, live `value.shen0` parsing, unshared and shared `value.shen0` layout/GC-slot invariants, bit-accurate ARM64 decoding/stepping for the instruction subset emitted by `encode-arm.shen0`, a semispace heap/forwarding/GC-copying `val_rel` layer (over a self-contained `kl_num`/`kl_val` pure subset mirroring `buriKLValue` so `hol4/shen0/` stays buildable via `Holmake --no_prereqs` without emitting artifacts in `hol4/`), a register bytecode validator with concrete end-to-end `kl_refines_bc` refinements, and ARM64 JIT block simulation plus end-to-end native `word32` translation validation (`buriShen0Arm64Jit` and `AnvilArm64Val`). It does not yet prove:

- the full heap/collector runtime AST parsed directly from `heap.shen0`/`promote.shen0`/`objects.shen0`/`storage.shen0`;
- `encode-arm.shen0` byte-buffer emission (`branch-le`) or non-parameterized fixed-word helpers; or
- end-to-end verification of the full compiler binary's emitted machine code beyond the extracted text-section integrity check.

## Actual `.dylib` Byte Verification (`AnvilBinaryVerify`)

[hol4/shen0/buriA64Script.sml](../hol4/shen0/buriA64Script.sml) covers the additional ARM64 instructions emitted by `shen-jit`'s `tools/shen0/shared.shen` (`SMULH`, `CMP ... ASR`, `B.cond`, `BRK`, `ADDS`, `SUBS`, `STP`, `LDP`, `STR` pre-index, `ADD` imm).

[atlas/integration/AnvilBinaryVerifyScript.sml](../atlas/integration/AnvilBinaryVerifyScript.sml) ingests the exact `word32` instructions extracted from disk via `scripts/extract-arm64-code.py --symbol anvil_fn_factor_fold --emit-sexp factor_fold.arm64.kl`, proves every word decodes cleanly (`factor_fold_bin_all_decode`, `factor_fold_bin_decoded`), proves normal execution returns `5w * x` (`factor_fold_bin_exec_ok`), and proves signed 64-bit overflow hits `BRK #0` (`factor_fold_bin_exec_overflow_traps`). Audited by [atlas/integration/anvil_binary_audit.sml](../atlas/integration/anvil_binary_audit.sml) (`ANVIL_BINARY_VERIFY_OK`, zero axioms); flipping 1 bit in `__TEXT,__text` causes proof failure.
