# ANVIL Proof-Carrying Bundle Integration (`anvil-buri-bundle-1`)

Búri verifies proof-carrying bundles emitted by `anvil forge --buri-bundle DIR`
over raw KLambda bytes (`spec.kl`, `residual.kl`, `entry.kl`, and optional
`cert.kl`), keeping ANVIL completely outside the trusted computing base.

## Setup

Restore the locked HOL4 K14 toolchain via Búri's Nix flake:

```sh
scripts/bootstrap-hol4
```

This populates `.tools/hol4-k14/bin` (verified live on Darwin arm64).

## Commands

- **Pre-proof integrity check** (SHA-256 digests, parenthesized KLambda,
  Shen no-backslash-escape string handling, `entry.kl` & `cert.kl` validation,
  and all-symbol RV64GC subset gate):
  ```sh
  make anvil-check ANVIL_BUNDLE=/path/to/bundle
  ```
- **Bundle checker & negative mutation tests**:
  ```sh
  make anvil-test
  ```
- **HOL4 K14 equivalence replay & negative mutation audit** (requires
  `HOL4_ROOT` / `.tools/hol4-k14/bin`):
  ```sh
  make anvil-prove ANVIL_BUNDLE=/path/to/bundle
  ```

## Bundle Contents Checked

- `spec.kl` — alpha-normalized (`V0`, `V1`, ...) pre-supercompilation KLambda
  definitions closed over transitive user callees.
- `residual.kl` — alpha-normalized post-supercompilation KLambda definitions
  closed over residual helpers and transitive user callees.
- `entry.kl` (optional; checked when `entry_kl` / `entry_kl_digest` is present)
  — alpha-normalized entrypoint closure excluding symbols in `residual.kl`.
- `cert.kl` (optional; checked when `cert_kl` / `cert_kl_digest` is present)
  — canonical S-expression hop chain `(cert-v1 (target <fn> (hop <pass> <from> <to>) ...))`.
- `certificate.json` — SHA-256 digests and untrusted advice.

## Files

- `scripts/anvil-check.py` — validates `anvil-buri-bundle-1` digest integrity,
  Shen string-literal tokenization (no backslash escaping), `entry.kl`,
  `cert.kl` (`(cert-v1 ...)`), the Phase 5 RV64GC excluded-symbol denylist
  across every symbol token outside strings (catching higher-order references
  such as `(fn eval-kl)`), and an AST call-head allowlist on `residual.kl`
  enforcing that every operator is in Búri's exact 36 `all_prims` ∪ 10
  `all_specials` (`hol4/buriKLSyntaxScript.sml`) ∪ `{"shen.f-error", "append"}`
  ∪ local `defun`s (minus excluded I/O/eval ops). `entry.kl` keeps the denylist
  so runtime I/O entrypoints remain accepted. Because `intern` is in
  `all_prims`, full dynamic-dispatch enforcement rests on HOL4 proof discharge
  and closed-binary reachability rather than static syntax checking alone.
- `atlas/integration/AnvilBaseScript.sml` — shared HOL4 K14 base theory
  consolidating `decimal`, `numbers`, `installDefs`, `go_env`, `fo_val`,
  `kl_list`, `findDef`, `parseDefForm`, `parseHopList`, `findTargetHops`,
  `parseTargetHops`, the `tau_reach` small-step reachability infrastructure,
  first-order equality reflexivity lemmas, and zero-comparison helpers for
  fast `computeLib` stepping.
- `atlas/integration/AnvilStepLib.sml` — shared SML helper library exposing
  `bytes`, `mk_eval_step_tac` (lazy `computeLib.EVAL_CONV` small-step tactic
  scrubbing store/body constants and rewriting lookup LHS keys),
  `trans_with_tac`, `eval_step_once_tac`, `repeat_n`, and `clean_thm` (auditing
  conclusion equality, zero hypotheses, zero free variables, clean tag, and zero
  axioms across the target theory, `AnvilBase`, `AnvilParse`, and
  `buriKLExamples`).
- `atlas/integration/AnvilFactorScript.sml` — multi-`defun` HOL4 K14 verifier
  opening `AnvilBaseTheory` and `AnvilStepLib` and using `run1` / `run3`
  to universally prove all present targets in `examples/factor.shen`
  (`anvil_factor_expr` `∀a b c`, `anvil_factor_comm` `∀a b c`, and
  `anvil_factor_fold` `∀x`) over raw bytes. When `cert.kl` is present, also
  verifies per-target hop chains (`hopChain1` / `hopChain3`) via
  `hops1_chain_equiv` / `hops3_chain_equiv`.
- `atlas/integration/anvil_audit.sml` — audits every present target's theorem
  conclusion, zero hypotheses, zero axioms (including `AnvilBase`), and clean tag.
- `atlas/integration/AnvilPacketScript.sml` — universal HOL4 K14 verifier for
  `examples/packet.shen` (`handle-frame`) over raw bytes, modeling
  ShenOSKernel `sys.kl`'s `append` via `sys_append_edefun`, stepping via
  `AnvilStepLib.mk_eval_step_tac`, and proving `anvil_packet_handle_frame` for
  all proper first-order KLambda lists (`∀xs. EVERY fo_val xs ⇒ ...`),
  including dead-branch elimination and exact empty-list `Error (XPrim PHd)`
  parity. When `cert.kl` is present, also verifies the 1-hop `sc` chain
  endpoints (`anvil_packet_hops_ok`).
- `atlas/integration/anvil_packet_audit.sml` — audits
  `AnvilPacket.anvil_packet_handle_frame` conclusion, zero hypotheses, zero
  axioms (including `AnvilBase`), and clean tag.
- `atlas/integration/AnvilTreeScript.sml` — universal HOL4 K14 verifier for
  `examples/tree.shen` (`fast-sum`) over raw bytes, defining `btree`,
  `kl_tree`, `rev_tree`, and `sum_tree`, stepping via
  `AnvilStepLib.mk_eval_step_tac`, and proving `mirror_tau`,
  `tree_sum_tau_spec`, `tree_sum_tau_res`, `sum_rev_tree` (via
  `INT_ADD_COMM`), and `anvil_tree_fast_sum` (`∀tr. ...`). When `cert.kl` is
  present, also verifies the 1-hop `sc` chain endpoints (`anvil_tree_hops_ok`).
- `atlas/integration/anvil_tree_audit.sml` — audits
  `AnvilTree.anvil_tree_fast_sum` (and `anvil_tree_hops_ok` when `cert.kl` is
  present) for exact conclusion, zero hypotheses, zero axioms (including
  `AnvilBase`), and clean tag.
- `atlas/integration/AnvilFutamuraScript.sml` — universal HOL4 K14 verifier for
  `examples/futamura.shen` (`fast-pipeline`, `run-loop`) over raw bytes.
  Dynamically extracts the gensymmed specialized loop helper name from
  `residual.kl` (no hardcoded suffix), steps via
  `AnvilStepLib.mk_eval_step_tac`, proves `anvil_futamura_fast_pipeline`
  (`∀x:int. ...` yielding `x + 5`) and `anvil_futamura_run_loop` (`∀n:num. ...`
  yielding `12 + 3 * &n` by induction on `n`). When `cert.kl` is present, also
  verifies both 1-hop `sc` chain endpoints (`anvil_futamura_hops_ok`).
- `atlas/integration/anvil_futamura_audit.sml` — audits
  `AnvilFutamura.anvil_futamura_fast_pipeline`,
  `AnvilFutamura.anvil_futamura_run_loop` (and `anvil_futamura_hops_ok` when
  `cert.kl` is present) for exact conclusion, zero hypotheses, zero axioms
  (including `AnvilBase`), and clean tag.
- `atlas/integration/AnvilGenericScript.sml` — generic HOL4 K14 verifier for
  arbitrary straight-line pure-integer KLambda targets (arity `0..4`) listed in
  `certificate.json`. Defines `runGen fuel bytes fnName args` and
  `hopsEndpoints`, parses `spec.kl` and `residual.kl` once via `formsListN` /
  `parseDefsN`, universally proves equivalence and integer termination
  (`anvil_generic_0`, `anvil_generic_1`, ..., plus combined `anvil_generic_all`)
  using `EVAL_TAC`, `integerRingLib.INT_RING_TAC`, and `intLib.ARITH_TAC`, and
  verifies `anvil_generic_hops_ok` when `cert.kl` is present.
- `atlas/integration/anvil_generic_audit.sml` — independently parses
  `certificate.json`, `spec.kl`, and `residual.kl`, recomputes each target's
  universal equivalence/termination goal, audits `clean_thm "AnvilGeneric"`
  (zero hypotheses, zero free vars, zero axioms across `AnvilGeneric`,
  `AnvilBase`, `AnvilParse`, and `buriKLExamples`, clean tag), checks
  `anvil_generic_hops_ok` when `cert.kl` is present, and prints
  `PASS anvil_generic <fn>`.
- `scripts/anvil-hol` — builds and caches the shared HOL4 base
  (`buri32/upstream/*.sml`, `buriKLExamplesScript.sml`, inline
  `AnvilParseScript.sml`, `AnvilBaseScript.sml`, and `AnvilStepLib.sml`) once
  into `_build/anvil/base`, keyed by `_build/anvil/base/base.stamp` (SHA-256 of
  `upstream.sha256`, `buriKLExamplesScript.sml`, `AnvilBaseScript.sml`,
  `AnvilStepLib.sml`, and the generated `AnvilParseScript.sml`). Dispatches
  exact specialized suites (`packet`, `tree`, `futamura`, `factor`) and falls
  back to `generic` (`AnvilGenericScript.sml` + `anvil_generic_audit.sml`) for
  any other non-empty target set. Each replay
  directory contains only `spec.kl`, `residual.kl`, `certificate.json`,
  optional `cert.kl`, and the single target `*Script.sml`, builds via
  `Holmake -I "$base_dir" --no_prereqs -j1 <Target>Theory.uo`, runs `hol`
  audits with `$base_dir` on `loadPath`, and executes per-target
  single-function negative mutation tests
  (`PASS changed residual rejected (<fn>)`).
- `tests/anvil_bundle.py` — unit & negative mutation tests for
  `scripts/anvil-check.py` (including `entry.kl`, `cert.kl`, `(fn eval-kl)`,
  the `all_prims` residual allowlist, unknown operator rejection, and
  backslash-terminated Shen strings).
