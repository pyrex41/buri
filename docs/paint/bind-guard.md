# Paint: guarded bound-now sites (decision item 8)

Draft, 2026-12-05. Worktree `paint-bind-guard`, branch `r3/paint-bind-guard`.
Paint only: the new Rocq file has **not been compiled** (no local Rocq in
this worktree; Docker and buri-lps were not used, per the task), so it may
not compile. No measurements are claimed. `spec/obligations.json` was not
edited, no existing statement was changed, and nothing was committed.

## What exists before this draft

- `rocq/JitFrontD.v`: `bind_site`, the checker for bound-now's expansion of
  `(shen.bind! X Y B (freeze E))`, and `bind_site_sound_statement`, its
  stated soundness. Both are D00's.
- The statement is **false as written**: `JitFrontInline.bind_site_unsound`
  and `JitFrontProlog.bind_site_unsound` are Rocq-checked refutations. A
  frozen body `(freeze id_key)` is accepted: on the source side it runs in
  the frozen closure's tagged environment, which binds `KLPort.id_key` to
  the closure's own cell; on the target side it runs in place and reads the
  caller's `id_key`. `bind_site`'s guards (`hidden`, `disjoint (fv ex)
  [a1; a2; a3]`) say nothing about `id_key`.
- `rocq/JitFrontInline.v`: the proposed guard. `reads_id (EFreeze x)` is
  `bound (fv x) id_key`; `bind_site_g` is `bind_site` preceded by
  `forallb (fun n => negb (reads_id n)) nargs`. Its soundness was not
  proved there. `bind_site_g_cx` pins that the guard rejects the refuted
  counterexample's site.
- `rocq/JitFrontProlog.v`: `bind_rule_sound`, a **proved** soundness theorem
  for a different checker (`bind_rule`, of the front-rule shape) for the
  same rewrite. It does not prove `bind_site` or `bind_site_g` sound:
  `bind_rule` checks `beq` (alpha-equivalence + thaw-in-place + let-as-do)
  where `bind_site` checks `inl_eq`, and it demands premises `bind_site`
  does not supply (the expansion's names disjoint from the scope `g`, the
  fourth parameter not `id_key` as a binder check, the kernel `do` read
  from `D` by lookup shape, arguments related by a recursive checker at
  every scope).

## This draft

New file `rocq/JitFrontBindGuard.v` (not registered in `Audit_Jit`,
`audit.d` or `modules.d`). It states, in one sentence:

> `bind_site_sound_g_statement`: for every sealed list and store `D` with
> `D_wf`, every `fold` (with `D_prims_fold` when `fold = true`) given the
> kernel `do` in `D`, every scope, source arguments and normalised
> arguments related pointwise by `KRef`, and every expansion accepted by
> the guarded checker `bind_site_g`, the source call
> `(ECall shen.bind! args0)` refines the expansion.

That is `bind_site_sound_statement` with `bind_site_g` for `bind_site`;
the premises and conclusion are otherwise the same text. The old
statement, both refutations, and every existing theorem are untouched.

### Proved vs Admitted (in the draft's own terms)

Proved (modulo the gap below; uncompiled paint, so "proved" means a full
proof script with no holes other than the named gap):

- `bind_site_g_frozen_not_id_key`: an accepted guarded site's frozen body
  does not read `id_key` — the guard read off for the argument shape
  `bind_site` accepts.
- `bind_site_g_inv`: an accepted guarded site decomposes into `bind_site`'s
  components (store shape, `nodupb`, `scoped`, the three `expr_eqb`
  argument matches, `fresh_seq`, the three `binder_ok`s, `disjoint`, the
  `inl_eq` acceptance) plus the `id_key` fact above. Mechanical inversion.
- `bind_site_sound_g`: the statement above, assembled from
  `bind_site_g_inv` and the gap.
- `bind_site_g_cx_rejected`: re-export of `JitFrontInline.bind_site_g_cx`
  (the guard refuses the refuted site). Checker behaviour, not soundness.

Admitted (exactly one, with a one-line gap comment in the file):

- `inl_eq_bind_gap`: soundness of `JitFrontD.inl_eq` at `bind_site`'s
  seeded substitution and renaming — fourth parameter thawed in place as
  the frozen body, first three renamed to the expansion's lets, `letdo`
  on — given the frozen body does not read `id_key`.

### Why the gap is a gap, and what closing it needs

Nothing proved today covers `inl_eq` in this seeding:

- `aeq_sound` (`JitFrontInline`) is alpha-equivalence only: no thawed
  frozen argument, no integer substitution, no folding, no depth cut.
- `beq_sound` / `bind_rule_sound` (`JitFrontProlog`) cover alpha + thaw +
  let-as-do, for `beq`, and the thaw side there is discharged by a
  recursive checker assumed sound at every scope. `inl_eq` instead
  discharges the thaw by syntactic equality with the frozen body, admits
  `SInt` substitution, folding under `fold = true` (which is why the
  statement keeps the `D_prims_fold` premise), and depth cuts against
  further callees in `D`. A proof must handle those cases against `KRef`,
  or first show the bind seeding cannot reach the ones it cannot handle
  (the seeded substitution has no `SInt` entry, but `inl_eq`'s recursion
  can still meet folding and depth-cut redexes inside `eB`).
- Bridging to `bind_rule_sound` instead would need, besides an
  `inl_eq`-to-`beq` bridge that folding and depth cuts falsify as a pure
  checker implication, the premises listed above that `bind_site` does not
  check. In particular `bind_site`'s `fresh_seq` speaks about the lets'
  values, not about the expansion's names versus the ambient scope `g`.

So the remaining work is one lemma about `inl_eq`, not a restatement of
the counterexample: the guard removes exactly the known unsound case
(`id_key` in the thawed body), and no other unsound case for `bind_site`
is known — but "none known" is not a proof, and this draft does not claim
one.

## Not done, deliberately

- No compile, audit registration, mutation run, or stage-0 site run: paint
  only, and the forbidden lanes were not used. Any number quoted from prior
  work (e.g. 37 bound-now sites) lives in the files cited above, not here.
- `JitFrontD.v` not edited: decision item 8 records that stating the
  guarded statement in D00's file is its owner's edit. If the statement is
  adopted, it should move there (as `bind_site_sound_g_statement`, next to
  `bind_site_sound_statement`) and this paint file should be deleted or
  reduced to the proof.
- `inline_site_sound_g` (the other half of item 8) not attempted here;
  the task was the bind half only.
