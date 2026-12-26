# ANVIL Bundle Verification (`anvil-buri-bundle-1`)

Búri verifies proof-carrying bundles emitted by `anvil forge --buri-bundle DIR` over raw KLambda bytes. ANVIL stays outside the trusted computing base: HOL4 K14 checks equivalence directly on the parsed bytes of `spec.kl` and `residual.kl`, and `scripts/anvil-hol` rejects mutated residuals.

## Setup

Restore the locked HOL4 K14 toolchain into `.tools/hol4-k14/bin`:

```sh
scripts/bootstrap-hol4
```

## Commands

```sh
make anvil-check ANVIL_BUNDLE=/path/to/bundle   # digests, syntax, and KLambda allowlist
make anvil-test                                 # unit and negative mutation tests
make anvil-prove ANVIL_BUNDLE=/path/to/bundle   # HOL4 K14 proof + mutation rejection
```

## Bundle format and static gate

[scripts/anvil-check.py](../scripts/anvil-check.py) validates:

| File | Required | Checked |
| --- | --- | --- |
| `spec.kl` | Yes | SHA-256 digest, parenthesized KLambda, no `[` or `]`, Shen no-backslash string rules |
| `residual.kl` | Yes | Same, plus RV64GC excluded-symbol denylist and AST call-head allowlist |
| `entry.kl` | If listed | Same, using the denylist so runtime I/O entrypoints (`output`, `pr`, `stoutput`) remain valid |
| `cert.kl` | If listed | SHA-256 digest and `(cert-v1 (target <fn> (hop <pass> <from> <to>) ...))` shape |
| `certificate.json` | Yes | Format version, SHA-256 digests, and non-empty target list (treated as untrusted advice) |

On `residual.kl`, every call-head operator must belong to Búri’s exact 36 `all_prims` ∪ 10 `all_specials` ([hol4/buriKLSyntaxScript.sml](../hol4/buriKLSyntaxScript.sml)) ∪ `{"shen.f-error", "append"}` ∪ local `defun`s (minus excluded I/O/eval/runtime ops and `shen-jit.*`/`shen.*` prefixes other than `shen.f-error`). `defun` is restricted to top level with symbol names and symbol parameter lists; `lambda`/`let` binders must be symbols; `type` checks only its value expression. Because `intern` is in `all_prims`, full dynamic-dispatch enforcement rests on HOL4 proof discharge and closed-binary reachability rather than syntax checking alone.

## Proof suites

[scripts/anvil-hol](../scripts/anvil-hol) dispatches exact specialized suites and falls back to `generic` for any other non-empty target set. Every proof has empty hypotheses, no free variables, zero axioms, and no `cheat`:

| Suite | Targets | What HOL4 K14 proves | Cached time* | Script / Audit |
| --- | --- | --- | --- | --- |
| `factor` | `factor-expr`, `factor-comm`, `factor-fold` | Universal integer equivalence (`∀a b c`, `∀x`) + `cert.kl` hop chains | ~50 s | [AnvilFactorScript.sml](../atlas/integration/AnvilFactorScript.sml), [anvil_audit.sml](../atlas/integration/anvil_audit.sml) |
| `packet` | `handle-frame` | Universal equivalence over proper first-order lists (`∀xs. EVERY fo_val xs ⇒ ...`), including empty-list `Error (XPrim PHd)` parity | ~14 s | [AnvilPacketScript.sml](../atlas/integration/AnvilPacketScript.sml), [anvil_packet_audit.sml](../atlas/integration/anvil_packet_audit.sml) |
| `tree` | `fast-sum` | Universal equivalence over `btree` (`∀tr. ...`), proving `sum_tree (rev_tree tr) = sum_tree tr` | ~24 s | [AnvilTreeScript.sml](../atlas/integration/AnvilTreeScript.sml), [anvil_tree_audit.sml](../atlas/integration/anvil_tree_audit.sml) |
| `futamura` | `fast-pipeline`, `run-loop` | `∀x:int` (`x + 5`) and `∀n:num` (`12 + 3 * &n`) by induction, dynamically extracting the gensymmed loop helper name from `residual.kl` | ~68 s | [AnvilFutamuraScript.sml](../atlas/integration/AnvilFutamuraScript.sml), [anvil_futamura_audit.sml](../atlas/integration/anvil_futamura_audit.sml) |
| `generic` | Any other non-empty set (arity 0–4) | Universal pure-integer equivalence + integer termination (`∃v. ... = SOME (VDone [] (Normal (VNum (NInt v))))`) + `cert.kl` hop endpoints | ~7–26 s | [AnvilGenericScript.sml](../atlas/integration/AnvilGenericScript.sml), [anvil_generic_audit.sml](../atlas/integration/anvil_generic_audit.sml) |

*\*Approximate wall times on macOS arm64 using the cached base theory, including negative mutation checks.*

## How replay caching works

- [AnvilBaseScript.sml](../atlas/integration/AnvilBaseScript.sml) holds the shared parsing, `tau_reach`, first-order value/equality, and hop-chain definitions and lemmas.
- [AnvilStepLib.sml](../atlas/integration/AnvilStepLib.sml) holds `mk_eval_step_tac` (lazy `computeLib.EVAL_CONV` stepping), `clean_thm` (auditing zero axioms across the target theory, `AnvilBase`, `AnvilParse`, and `buriKLExamples`), and the shared `readTargetNames` JSON scanner (with `\uXXXX` BMP UTF-8 support).
- `scripts/anvil-hol` builds upstream Búri theories, `AnvilParse`, `AnvilBase`, and `AnvilStepLib` once into `_build/anvil/base` keyed by `base.stamp` (guarded by `.base.lock` for concurrent runs). Each replay compiles only the target `*Script.sml`, audits all theorems, mutates each target `defun` in turn to verify rejection (`PASS changed residual rejected (<fn>)`), and records `replay.sha256`.
- [tests/anvil_bundle.py](../tests/anvil_bundle.py) tests the checker directly (digests, `entry.kl`, `cert.kl`, `(fn eval-kl)`, `all_prims` allowlist, bare `]`, unchecked binders, `type` annotations, and backslash-terminated Shen strings).
