# Paint: inline-int-arg checker (`rocq/JitFrontInlineInt.v`)

Status: **draft paint. It may not compile** — no Rocq was run for it (the only
Rocq 9.3.0 in reach is the `buri-lps` opam tree, which this task does not use,
and no Docker was run). Treat every proof below as *stated and scripted*, not
measured, until `scripts/prove`-equivalent compilation in a proper lane says
otherwise.

## What it is

`lower.shen`'s inliner, when an argument is an integer constant, does not bind
it to the callee's fresh names: it substitutes the constant for the parameter
in the body ("inline-numbers"). In Rocq that is the `SInt z` case of
`JitFrontD.sarg`, decided inside `JitFrontD.inl_eq` (a free parameter `p` with
`sg p = SInt z` against the constant `z`) and read off a site by
`JitFrontD.peel`. The neighbouring full statement,
`JitFrontD.inline_site_sound_statement`, is **not** proved, and as written it
is false: `JitFrontInline.inline_site_unsound` refutes it with a *frozen*
argument (`SFrozen`) whose body reads `KLPort.id_key`. Integer arguments carry
no term, no free names and no `id_key`, so the integer-only fragment avoids
that counterexample. This paint isolates exactly that fragment:

- `subst_int sg e` — the substitution itself (a list of `(name, Z)` pairs).
  Binders shadow it (`ELam`, `ELet` body, `EDefun` parameters), and `id_key`
  is removed under `ELam`/`EFreeze`, where that name is the closure's own
  identity cell (`KLPort.tagged_env`), never a parameter.
- `chk_inline_int sg g e0 e` — the checker: substituted names distinct and
  disjoint from the target scope `g`, the substituted body scoped in `g`, and
  `JitFrontD.aeq [] (subst_int sg e0) e` (alpha-equivalence). It has no case
  for a frozen argument, a folded `+`/`-`, or a depth cut, so those shapes are
  rejected, not silently accepted. Examples in the file pin acceptance, a
  wrong constant rejected, lambda shadowing, no substitution of `id_key`
  under a freeze, and a thaw shape rejected.
- `chk_inline_int_site D f nargs e` — the site form: `JitFrontD.peel` over
  `f`'s lowered body in `D`, requiring *every* parameter to be
  integer-substituted (no kept fresh let, none frozen), then
  `chk_inline_int` on the remaining body. Checker only; see the gap.

## The theorem

`chk_inline_int_sound`: for every `sealed` and `D` with `D_wf`, if
`chk_inline_int sg g e0 e = true` then
`KRef sealed D g (subst_int sg e0) e`.

It is one application of the already-proved `JitFrontInline.aeq_sound` to the
substituted body — in the style of `JitFrontSugar`'s `chk_*_sound` theorems
(checker acceptance ⇒ `KRef`), and it uses no transitivity of `KRef` (which
does not hold in general). No existing theorem is weakened or changed; there
is no `Axiom` command and no new axiom is intended.

## The one gap

Exactly one `Admitted`, `subst_int_lets_gap`, with its gap in one line in the
source: the let-chain `lets_int sg e0` (each substituted parameter let-bound
to its integer, the shape a call site actually runs) refines to
`subst_int sg e0`. That is the general substitution-of-a-literal lemma under
closures, which `rocq/JitFrontChainTest.v`'s header records that no file
proves yet (its `rule_let_lit` covers only `(let X L X)`).

Consequence, stated plainly: `chk_inline_int_sound` is a theorem about the
**substituted body**, not about a call `ECall f args0`, not about
`JitFrontD.inl_site`, and not about `inline_site_sound_statement`. Closing
the site-level statement still needs the gap above plus the (separately
refuted, `SFrozen`) parts this checker deliberately excludes.

## Counts

None change. The "~447 dependents" attached to this experiment in
`TODO.md` is a **forecast recorded there, not a measurement made here**; no
site was counted, no judge was run, and the full-pipeline validated count
stays UNKNOWN. For the same reason `docs/STATUS.md` is not updated: the
proven boundary (which definitions validate) does not move.
`spec/obligations.json` is untouched.

## Files

- `rocq/JitFrontInlineInt.v` (new; module `JitFrontInlineInt`)
- `rocq/modules.d/70-jit.list` (registers `JitFrontInlineInt` after
  `JitFrontInline`, on which it depends)
- `docs/paint/inline-int.md` (this file)

Theorem names: `chk_inline_int_sound` (proved, modulo compilation);
`subst_int_lets_gap` (**Admitted — the only gap**). Not added to
`rocq/Audit_Jit.v`: an audited `Print Assumptions` would list the admitted
gap, and the audit counts are a lane decision, not paint.
