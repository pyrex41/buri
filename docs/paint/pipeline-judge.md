# Paint: stage-0 pipeline judge (draft)

Status: **draft sketch — may not compile, not run, no count known.**
Draft entry points: `rocq/JitPipelineJudge.v` (`JitPipelineJudge.pipeline_judge` /
`pipeline_tally` / `pipeline_validated`) and its reader-only driver
`tests/shen-jit/pipeline_judge.py`. No new axioms; nothing `Admitted`; no new
theorem is claimed — the would-be soundness statement is a comment in the `.v`.

**The full-pipeline validated count is UNKNOWN until the judge is run.**
Do not write any "N of …" figure for it anywhere. In particular, do not reuse
another judge's tally (the source judge's, the emit judge's, or a census
number) as if it were this pipeline's: this judge conjoins links no existing
tally conjoins, so its count is a different, not-yet-computed quantity.

## Current judge (what exists today)

There is no full-pipeline judge at this commit. The pieces are:

- `tests/shen-jit/judge_split.sh` + `judge_split_rocq.sh`: run the existing
  stage 0 judge (`rocq/JitLowerStage0.v`: `judge`/`judge_all`/`tally`, source
  form + `.sbc` → `JitLowerCheck.check_fn`) three ways (src / nf / tf
  witnesses). Acceptance there is about the emit side against each form; the
  erasure is untrusted and no front-end proof is involved.
- `scripts/check-shen-jit.sh`: the opt-in lane gate. Compiles the `Jit*`
  Rocq files, runs the same source judge per file and pins the per-file
  counts against `tests/shen-jit/stage0-accepted.txt`, plus the image check
  (`JitImage`) and the differential tests. Anything it prints is a
  source-judge / emit count, not a validated-pipeline count.
- `tests/shen-jit/judge_hooks.sh`: `JitEmitCheck.judge_emit` with a hook
  module, compared per definition against the source judge.
- `tests/shen-jit/stage0_residuals.py`: writes `stage0-residuals.txt` from
  `judge_split.sh` output (Rocq verdicts, Python census of first blockers).

## Pipeline shape in the draft

Per definition, inputs are the four trees the existing readers tokenize
(`stage0_to_rocq.py` modes): `.forms` (source), `.share` (share witness),
`.norm` (norm witness), `.sbc` (code object).

1. **Share link** — source body → share body.
2. **Front link** — share body → `erase(norm witness)`, accepted if *any*
   included front checker accepts (disjunction: each is separately sound to
   `KRef`, and no proved composition/transitivity lets us chain them into
   one recursive checker yet).
3. **Emit link** — erased norm → code object.

A definition validates iff all three links accept. The tally counts
accepted / rejected-at-share / rejected-at-front / rejected-at-emit /
unparsed, and `pipeline_validated` is just the accepted component of the
computed tally.

## Checkers included (each already proved in its home file)

| Checker | Home | Proved soundness it rests on |
| --- | --- | --- |
| `JitFrontShare.judge_share` / `check_share` | `rocq/JitFrontShare.v` | `judge_share_sound`, `check_share_sound` (premises: `D_wf`, kernel `thaw` in D (HT), `hd`/`tl` prims in D (HP)) |
| `JitFrontSugar.chk_front` (cong + cond/sugar/thaw/trap families) | `rocq/JitFrontSugar.v` | `chk_front_sound` (`D_wf` only) |
| `JitFrontCopyFold.cf_chk` (fold-cons, fold-arith, copy congruence) | `rocq/JitFrontCopyFold.v` | `cf_chk_sound` (`D_wf` only) |
| `JitFrontCopyFold.cc` with `no_hook` (thaw/lam/intro/bind copy) | `rocq/JitFrontCopyFold.v` | `copy_chk_sound` (`D_wf` only); subsumes `cf_chk`, wired explicitly anyway |
| `JitFrontD.aeq` (alpha-equivalence) | `rocq/JitFrontD.v`, proved in `rocq/JitFrontInline.v` | `aeq_sound` |
| `JitFrontCheck.fchk` over `JitFrontProlog.bind_rule`, `cut_rule` | `rocq/JitFrontCheck.v`, `rocq/JitFrontProlog.v` | `fchk_sound` (needs `FrontHyps` + `Forall rule_sound`); `bind_rule_sound`, `cut_rule_sound`. Draft glue: Prolog restates `rule`/`rule_sound`, so this application may not typecheck as written |
| `JitNormStage0.judge_norm` (emit link) | `rocq/JitNormStage0.v` over `JitLowerCheck.check_fn` | `judge_norm_sound`, `check_fn_sound`. Its `FrontEndUnchecked` marker is *not* carried into a pipeline acceptance |

Store construction is not a checker: the draft takes `sealed`/`D` as
parameters and a real run must build `D` per definition with
`JitFrontD.D_of` / `rows_of` and discharge `D_of_wf`, HT/HP and `FrontHyps`
before any acceptance is read as `KRef`.

## Checkers deliberately left out

- **`JitLowerStage0.judge` (the source judge)** — checks code directly
  against the *source* body; as a pipeline stage it would bypass the front
  links entirely. It stays as the comparison baseline (`judge_norm` already
  reports its verdict in its `src` field), not a stage.
- **`JitEmitCheck.judge_emit` / `check_emit_with H`** — proved
  (`judge_emit_sound`), but it is an alternative emit judge over the source
  body with hook families, duplicating the emit link rather than extending
  it. Wiring a non-base `Hooks` record in is a separate decision; the base
  hooks coincide with `JitLowerCheck`'s checker.
- **`JitFrontD.inl_site` / `bind_site` and the guarded `inl_site_g` /
  `bind_site_g`** (`rocq/JitFrontInline.v`, `rocq/JitFrontProlog.v`) — the
  unguarded statements are *refuted* (`inline_site_unsound`,
  `bind_site_unsound`: the `id_key` frozen-argument hole); the guarded
  versions reject the counterexamples but their soundness is **not proved**.
  Including either would poison the judge. Sealed inlining therefore has no
  front link in this draft, and definitions needing it reject at the front
  link — that is expected, not a bug in the draft.
- **`JitFrontProlog` deref=** — no rule exists and none is sound for every
  store (`deref_eq_unsound`).
- **Dynamic-application uncurrying** (`norm-apply` on a dynamic callee) —
  refuted against `KRef` (`uncurry_not_kref` in `JitFrontCopyFold.v`);
  neither `cf_chk` nor `cc` accepts it. (Known-lambda uncurry *is* in, via
  `cc`'s lam case.)
- **`JitFrontChainTest` toy rules** (`rule_if_true`, `rule_let_lit`) —
  synthetic composition test of `fchk`, explicitly not lower.shen rules;
  they gate no stage 0 count.
- **`JitFrontProlog.bind_rule_run` / `prolog_scan`, `JitFrontD` reports,
  `stage0_census.py` / `pass_census.py` / `feature_census.py`** — test
  harnesses and Python censuses (e.g. `bind_rule_run` uses an
  accepts-everything recursive checker). Evidence about checker behaviour,
  never a soundness link; Python must not decide acceptance anyway.
- **`JitImage.check_def` / `image_code_ok`** — proved, but it says image
  code objects equal stage 0 code objects (loading fidelity), nothing about
  front/emit semantics. A pipeline acceptance must not be read as covering
  it, nor vice versa.

## What running it would take (not done here)

1. Fix the draft glue in `JitPipelineJudge.v` (module-qualified signatures,
   the Prolog `rule` restatement, recovering the share body without
   re-parsing, per-definition `D` from `JitFrontD.D_of` instead of one
   global `D`).
2. Generate inputs with `capture_passes.sh` / `stage0_to_rocq.py` modes and
   compile in the lane environment (`judge_split_rocq.sh`-style), then let
   Rocq compute `pipeline_tally` — only then is there a count to report,
   and reporting it must keep the link-by-link breakdown and the premises
   (`D_wf`, HT/HP, `FrontHyps`) attached.
