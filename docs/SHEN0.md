# Shen/0 Verification Track (`shen-jit` v0.23)

Búri’s `hol4/shen0/` track opens direct HOL4 K14 verification of `shen-jit` `v0.23`’s self-hosted Shen/0 runtime (`src/runtime/core/value.shen0`).

## Why Shen/0 simplifies the proof stack

The earlier [v0.21 track](SHEN-JIT.md) had to bridge a C runtime, SLJIT, and compiled RV64GC machine code. In `v0.23`, the runtime and JIT compiler are written directly in Shen/0 — a small, typed, first-order 64-bit word language with explicit integer shifts (`shr` logical, `i64.shr` arithmetic), wrapping addition (`wrap+`), enums, layouts, and `jump-table` dispatch. That eliminates C undefined behavior and SLJIT translation from the value/GC-layout proof boundary and lets HOL4 K14 verify the exact runtime definitions directly over `word64`.

## Lockfile and replay command

The upstream release and file digest are pinned in [ports/shen-jit/v023.lock.json](../ports/shen-jit/v023.lock.json) (`v0.23`, commit `558276765525a32867c28a8a8127adfd7a13a1ca`, kernel `43.9`, `value.shen0` SHA-256 `541b3fa32d0e8fa83b20038f65e2f72c51d586140ee8e09cd95e0a01c49cc814`).

With HOL4 K14 installed (`scripts/bootstrap-hol4`, or via `HOL4_ROOT`), run:

```sh
make check-shen0
```

This compiles `buriShen0CoreTheory` and `buriShen0ValueTheory` with `Holmake` and runs [audit_shen0.sml](../hol4/shen0/audit_shen0.sml), verifying exact conclusion `aconv`, empty hypotheses, no free variables, disk/empty tags, and zero axioms in both theories.

## Verified theorems

| Theory | Theorem(s) | Statement |
| --- | --- | --- |
| [buriShen0Core](../hol4/shen0/buriShen0CoreScript.sml) | `s0_eval_mono` | Fuel monotonicity for the 64-bit word/expression big-step evaluator (including `S0JumpTable` and `S0Ashr`). |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `eval_tag`, `eval_ptr`, `eval_pointerp`, `eval_fixp`, `eval_fix`, `eval_fixval`, `eval_header`, `eval_headerp`, `eval_type`, `eval_size`, `eval_extent`, `eval_words`, `eval_first`, `eval_count` | Exact `s0_eval` correspondence between the `value.shen0` AST (`value_prog`) and closed-form HOL4 `word64` definitions for all 14 functions. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `fix_is_fix`, `fix_not_pointer`, `fix_not_header` | Fixnums have tag `..00` and are disjoint from heap pointers and object headers. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `fixval_fix`, `fix_fits_iff` | Exact signed 62-bit round-trip (`vfixval (vfix n) = n`) and equivalence with `-2^61 ≤ n < 2^61`. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `header_is_header`, `header_not_pointer`, `header_not_fix` | Headers carry tag `7w` and are disjoint from heap pointers and fixnums. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `type_header`, `size_header` | Field extraction recovers `t <+ 16w` and `n <+ (1w << 56)` (with `t <+ 32w`, admitting bit 7 `vm-shared`) from `vheader t n`. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `ptr_aligned`, `ptr_idem` | `vptr` clears the low 3 tag bits (8-byte alignment) and is idempotent. |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `words_ge_2` | Every managed object type `1..11` with `n <+ (1w << 55)` has size `≥ 2` words (room for Cheney forwarding marker and target address). |
| [buriShen0Value](../hol4/shen0/buriShen0ValueScript.sml) | `managed_slots_in_bounds`, `pair_slots_in_bounds` | For every managed object type `1..11` (`n <+ (1w << 55)`) and every pair boundary (`¬vis_header h`), `first + count ≤+ words`. |

All 30 audited theorems have zero `cheat`, zero `mk_thm`, and zero axioms.

## Scope

`v023.lock.json` and `hol4/shen0/` currently cover the pure Shen/0 expression/word core semantics and `value.shen0` layout and GC-slot invariants. They do not yet prove:

- the full heap/collector runtime (`heap.shen0`, `promote.shen0`, `objects.shen0`, `storage.shen0`);
- `encode-arm.shen0` instruction encoding against an L3 ARMv8 model; or
- end-to-end JIT emitter and bytecode-lowering correctness.
