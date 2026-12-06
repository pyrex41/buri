# Fixed names in `D_wf` (decision item 9) — paint

Status: DRAFT paint. Not compiled (no Rocq run made for this change; may not
compile). No new axioms, no `Admitted` added, no measurements claimed.
`spec/obligations.json` untouched.

## The definition change

One place, the smallest one: `JitKRef.JitKRef.D_wf` in `rocq/JitKRef.v`.
It was `Forall (fun p => In (fst p) sealed) D /\ NoDup (map fst D)`; now each
entry is either a sealed name, or exactly `(of_string "+", FPrim PAdd)`, or
exactly `(of_string "-", FPrim PSub)`. `sealed` itself, `jit_rules`,
`is_fixed_name`, `StoreHas`, and every `*_statement` in `JitKRef.v` are
unchanged; `JitKTerm`'s separate `D_wf` is untouched (not a KRef use).

Why this is the right seam (by reading `JitFrontD.v` interface item 2 and
`JitProfile.v`): `+`/`-` need not join `sealed` — `defun_allowed` under
`jit_rules` already refuses every `is_fixed_name`, and `+`/`-` are in the
primitive table `is_fixed_name` scans. So their store binding is stable for a
whole run for the same reason a sealed name's is, only pointwise.

## Theorems touched (proof changed)

| Theorem / lemma | File | What changed |
| --- | --- | --- |
| `storehas_stable` (`storehas_stable_statement`) | `rocq/JitKRefBase.v` | Re-proved. It was the one KRef proof that destructed `D_wf`'s `Forall` into `In f sealed` and closed by `sealed_stable`. Now case-splits: sealed entry → `sealed_stable` as before; `(+ , FPrim PAdd)` / `(- , FPrim PSub)` entry → new `fixed_stable` at the fixed name. |
| `fixed_step` (new) | `rocq/JitKRefBase.v` | New lemma beside `sealed_step`, same `step_gfd` argument: a step whose only `gfuns` change is a `defun_allowed` defun cannot touch `f` when `is_fixed_name f = true` (the refusal is the first disjunct of the same `negb (... \|\| ...)`). |
| `fixed_stable` (new) | `rocq/JitKRefBase.v` | New, induction on `star` exactly as `sealed_stable`, from `fixed_step`. |
| `plus_fixed`, `minus_fixed` (new) | `rocq/JitKRefBase.v` | New: `is_fixed_name (of_string "+") = true` and likewise `"-"`, each by `reflexivity` (the `hd` precedent, `JitProfile.jit_defun_fixed_refused`). Paint risk: if `is_fixed_name` does not reduce by `reflexivity` on these two literals, both need a `vm_compute`/`existsb` proof — expected one line each, not yet run. |
| `D_of_wf` | `rocq/JitFrontD.v` | One tactic word: the `Forall` step now goes `left.` before `apply Inc`, since sealed membership is now the first disjunct. Statement unchanged; a `D_of` store still contains no `+`/`-` entries. |
| `deref_eq_unsound` | `rocq/JitFrontProlog.v` | Proof only: its inline `Dw : D_wf dx_sealed dx_D` assertion now goes `left.` before `apply in_map`. Statement unchanged. |

## Theorems assessed by reading, not touched

Every other KRef use of `D_wf` takes it opaquely and only passes it on, so
the weaker (larger) `D_wf` reaches them unchanged; their statements are
byte-identical because no `*_statement` text changed:

- `rocq/JitKRefGround.v`: `vrefl`, `store_refl_of_fundamental`,
  `adequacy_of_fundamental` (pass `Dw` to the fundamental hypothesis / `vrefl`).
- `rocq/JitKRefCompatCtl.v`: `ERel_defun` (uses `D_wf` only through
  `storehas_stable`, re-proved above). Header comment updated to say so; no
  proof text changed.
- `rocq/JitKRefFund.v`: `fund_step` (via `ERel_defun`), `fund_gen`,
  `fund_at_all`, `fundamental`, `KRef_refl`, `compat_trap`, `compat_app`,
  `compat_call`, `store_refl`, `adequacy`, `call_preservation_src`.
- `rocq/JitKRefBase.v`: `sealed_step`, `sealed_stable` — unchanged; they are
  about `sealed` alone and remain true as stated.
- Empty-`D` constructions (`JitKRefCallNoTableCex`, `JitEmitSim`:
  `D_wf [] []` by `split; constructor`) are unaffected: `Forall []` does not
  depend on the predicate.

## Admitted gaps

None. No `Admitted`, no axiom, in any file above.

## Not done / residual risks (honest, not measured)

- Not compiled: no Rocq run was made, so `plus_fixed`/`minus_fixed` by
  `reflexivity`, `pair_equal_spec` on the pair equalities in
  `storehas_stable`, and the two `left.` insertions are read-checked only.
- Other `D_wf` *constructions* outside the KRef files that build the `Forall`
  from sealed membership with generic tactics (e.g. in `JitFrontShare.v`,
  the `cx` assertion in `JitFrontProlog.v`) were not touched: most go through
  `constructor`/`tauto`/`assumption`, which may or may not pick the new first
  disjunct. They are the first thing a compile pass should check; if one
  fails it needs the same one-word `left.` fix, not an `Admitted`.
- `D_prims_fold` (in `JitFrontD.v`) is now *admissible* but still never holds
  of a `D_of` store — no builder adds the two `FPrim` entries yet. Wiring a
  builder to add them is a separate change, not painted here.
- Stale prose pointing at the old shape was updated where read:
  `JitFrontD.v` interface item 2, `JitFrontCopyFold.v` fold-arith note,
  `JitKRefCompatCtl.v` defun note, and the comment above `D_wf` itself.
