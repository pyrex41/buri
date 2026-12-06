# Source profile for Shen/JIT (decision item 7) — DRAFT

Status: draft. `rocq/JitProfileSrc.v` is registered in `rocq/modules.d/70-jit.list`
(after `JitProfile`), but it has **not been compiled in this checkout**: no Rocq
toolchain was available on the drafting machine, and no other lane's toolchain was
borrowed. Treat every proof script below as unexecuted until `make prove` (or an
equivalent `coqc` over the module list) runs it. No measurements are reported here,
and none were taken. `spec/obligations.json` is untouched; this draft proposes
statements, it does not discharge or edit any ledger item.

## What "source profile" means here

`rocq/JitProfile.v` states Shen/JIT's deviations at the KLambda level
(`jit_profile`, `jit_rules`). The three properties in this item are not decided
there — they are decided by the bytecode model, `rocq/JitBytecode.v`
(`JitBytecode.prim_step`, pin 934cfa5 / 0.6, after `prims.c`). So the theorems are
stated against `prim_step`, in a new file, rather than by editing `JitProfile.v`:
the diff is one new file plus one registration line, and no proved statement in
`JitProfile.v` moves.

Each property below is one sentence — the sentence the file states — followed by
what is proved locally and what is `Admitted`, each `Admitted` carrying its gap in
one line in the source.

## The three properties

1. **absvector length bound.** A length `n` is accepted exactly when
   `0 <= n < 281474976710656` (2^48), and then the allocated vector has
   `Z.to_nat n` cells, each the fill (`shen.fail!`); outside the bound,
   `absvector` raises `absvector: ~S is not a valid length` naming the length.
   (`JitProfileSrc.absvector_valid`, `absvector_allocates`, `absvector_rejects`.)

2. **Real error-to-string text.** `error-to-string` of an exception returns its
   stored message with the carried value shown (60-byte cut) substituted for
   `~S`, or appended after a space when there is no `~S` — and the message itself
   when the exception carries no value; of a non-exception it raises
   `error-to-string: ~S is not an exception` naming the value.
   (`error_to_string_cleared`, `error_to_string_with_value`,
   `error_to_string_of_exception`, `error_to_string_non_exception`.)

3. **IO home prefix and stream state.** `open` and `shen-jit.read-file` ask the
   environment for `*home-directory*` (the string in that global, or nothing when
   it is absent or not a string) prepended to the given path, and no other
   primitive prefixes; a stream is an `OStream (handle, direction, open?)` cell —
   open installs `(h, dir, true)`, close flips it to `false` and returns `[]`,
   `read-byte` requires `(in, true)` and `write-byte` `(out, true)`, and anything
   else raises naming the stream without an environment request.
   (`src_home`, `src_home_string`, `src_home_none`, `src_home_non_string`,
   `open_requests_home_path`, `read_file_requests_home_path`,
   `open_installs_open_stream`, `read_byte_refuses_non_input`,
   `write_byte_refuses_non_output`, `close_of_closed_stream`.)

## Proved locally (pure / definitional steps)

- `absvector_cells_length`: the cell list's length is `Z.to_nat n` (`repeat_length`).
- `absvector_valid_iff_not_rejected`: the model's reject test
  `(n < 0 || 2^48 <= n)` is false exactly on `absvector_valid n`.
- `error_to_string_cleared`, `error_to_string_with_value`: both are
  `exception_text` by destructuring the carried value.
- `error_to_string_non_exception`: by destructuring the argument; every
  non-`VExn` constructor reduces to the raise.
- `src_home_string`, `src_home_none`, `src_home_non_string`: `src_home` by
  destructuring the `*home-directory*` lookup.
- `read_byte_refuses_non_input`, `write_byte_refuses_non_output`,
  `close_of_closed_stream`: by destructuring the stream cell; the valid
  combination is excluded by hypothesis, the rest reduce in `prim_step`.

## Admitted (each with its one-line gap in the source)

- `absvector_allocates` — unfolding `alloc`/`ret_to` in `prim_step` and
  tget-after-tset on the heap is not yet done.
- `absvector_rejects` — the reject test against `~ absvector_valid n` is not yet
  connected to `prim_step` (the boolean half, above, is proved).
- `error_to_string_of_exception` — `prim_step`'s `VExn` branch is not yet
  unfolded past its `tget` match; the missing-cell `MStuck RBadCode` case is
  separate and also unstated.
- `open_requests_home_path` — `POpen`'s direction dispatch and its `go`
  continuation are not yet unfolded.
- `read_file_requests_home_path` — the `PReadFile` branch is not yet unfolded
  against `src_home`.
- `open_installs_open_stream` — the `JOpened` continuation (allocating the
  `OStream`, writing the `VStream`) sits inside `prim_step`'s `MIO` continuation
  and is not yet extracted.

## Known gaps this draft deliberately does not bridge

- **KL level.** Property (2) is false of `JitProfile.jit_profile` as written:
  `jit_sys_message` returns `"error"` for every exception except division-by-zero
  and cond-failure, because an exception value at KL level does not carry its
  message (ledger `OB-JIT-ERROR-TEXT`). These theorems are bytecode-level only;
  no KL statement is claimed, and none should be read into them.
- **C level.** Nothing here shows `prims.c` refines `prim_step`, the emitted
  machine code refines either, or the environment honours a `JOpen`/`JReadFile`
  request as the continuation assumes. Those remain the existing obligations;
  this file neither discharges nor renumbers them.
- **Audit.** `JitProfileSrc` is not imported by `rocq/Audit_Jit.v`: its
  `Admitted` theorems would surface there as assumptions, which is what the
  audit exists to catch. Add it only when the `Admitted` list is empty.
- **Filled vectors.** `PFilledVector` shares the 2^48 bound in `prim_step`; only
  `PAbsvector` is stated here. Extending (1) is one more statement of the same
  shape, left out to keep the draft to the item as asked.
