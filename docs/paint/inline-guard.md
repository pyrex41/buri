# Inline guard (decision item 8) — paint draft

Status: DRAFT. May not compile. Nothing here is a measurement, and no compile,
test or site run was performed for this draft (no Rocq toolchain was used;
Docker / `buri-lps` were not used, per instructions). `spec/obligations.json`
is unchanged and still records item 8 as open; this draft does not discharge it.

## Files

- `rocq/JitFrontInlineGuard.v` — new, standalone. Not registered in
  `rocq/Audit_Jit.v`, `rocq/modules.d` or `scripts/check-shen-jit.sh`.
- This note. No other file is changed: in particular
  `rocq/JitFrontD.v` and its unguarded `inline_site_sound_statement` are
  untouched, in statement and in meaning, and
  `JitFrontInline.inline_site_unsound` still refutes that unguarded statement.

## The guarded statement, in one sentence

`inline_site_sound_g` says: for every sealed list and store `D` satisfying
`D_wf` (plus `D_prims_fold` when `fold = true` and `D_has_kernel_do` when
`letdo = true`), every call `ECall f args0` refines to the expansion `e`
whenever the guarded checker `JitFrontInline.inl_site_g` accepts the site
(i.e. `JitFrontD.inl_site` accepts it and no normalised argument is a frozen
term whose body reads `KLPort.id_key` free) and each source argument refines
its normalised argument (`Forall2 (KRef sealed D g) args0 nargs`).

It is stated as `inline_site_sound_g_statement sealed D`, with
`Theorem inline_site_sound_g : forall sealed D, inline_site_sound_g_statement sealed D.`
beside it, mirroring the unguarded statement's premises and conclusion with
only the checker swapped.

## Why the guard

The unguarded statement is false, not merely unproved: a frozen argument
`(freeze id_key)` thawed in place reads the closure's own identity cell on
the source side and the caller's `id_key` (or raises `XUnboundVar id_key`)
on the target side, and neither `frozen_free`, `hidden` nor `bind_site`'s
disjointness guard excluded `id_key` (`JitFrontInline.inline_site_unsound`,
`cx_not_KRef`). `inl_site_g` (already defined in `rocq/JitFrontInline.v`)
adds exactly the rejection of that shape on the normalised arguments.

## Proved vs. Admitted (in the draft, subject to it compiling)

Proved — small, and deliberately only about the checker, not soundness:

- `inl_site_g_site`: a guarded-accepted site is an unguarded-accepted site
  (re-export of `JitFrontInline.inl_site_g_inl_site`).
- `inl_site_g_no_reads_id`: from `inl_site_g … = true`, the argument guard
  `forallb (fun n => negb (reads_id n)) nargs = true` holds on its own.
- `inline_site_g_rejects_cx` (Example): the guarded checker rejects the
  counterexample site (`D_cx`, `f_cx`, `[freeze id_key]`, `EVar id_key`)
  that the unguarded checker accepts and `cx_not_KRef` proves is not a
  refinement.

Admitted — the theorem itself:

- `inline_site_sound_g` is `Admitted`, after intro-ing the hypotheses and
  posing the two proved guard facts above. The single one-line gap note at
  the `Admitted` says why: no KRef lemma yet relates `inl_eq`'s integer
  substitution (`SInt`), thaw-with (`SFrozen`), depth-cut, `fold` or
  `letdo` cases to a call; the guard removes only the `id_key` thaw case.
  `aeq_sound` (proved in `JitFrontInline`) covers only the alpha-equivalence
  core of `inl_eq`, so it does not close the general site, where `peel` /
  `peel_params` also have to be related to evaluating the call's arguments
  in order, under `D_wf`, in an arbitrary scope `g`.

No `Axiom` is declared. The `Admitted` is itself an assumption any later
`Print Assumptions` audit would report, so this file must not be added to
`Audit_Jit` or counted as proved until that proof is finished; finishing it
is the F-inline work item 8 was waiting on (an `inl_eq`-to-KRef induction
parallel to `aeq_sound`, plus substitution/thaw/cut/fold/letdo lemmas).

Out of scope here, per the task: the guarded bind statement
(`bind_site_sound_g`) is not stated in this file, and the refuted unguarded
bind statement and its two refutations are likewise untouched.

## Compile status

UNKNOWN / not run. Draft was written by mirroring `JitFrontInline.v`'s
imports, module aliases (`F`, `J`) and the section-closed forms of `KRef` /
`D_wf`; likely friction points on a first compile are those qualified names
(`J.reads_id`, `J.xfz`, `F.D_prims_fold`, `F.D_has_kernel_do`) and whether
`exact J.inl_site_g_cx` / `exact J.inl_site_g_inl_site` typecheck without
unfolding. Treat every "Proved" above as "proof script written, not yet
kernel-checked" until someone runs the Shen/JIT Rocq lane on this file.
