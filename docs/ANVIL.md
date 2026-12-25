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
  `cert.kl` (`(cert-v1 ...)`), and the Phase 5 RV64GC subset gate across every
  symbol token outside strings (catching higher-order references such as
  `(fn eval-kl)`).
- `atlas/integration/AnvilFactorScript.sml` — multi-`defun` HOL4 K14 verifier
  using `formsListN`, `parseDefsN`, `installDefs`, `findDef`, `run1`, and `run3`
  to universally prove all present targets in `examples/factor.shen`
  (`anvil_factor_expr` `∀a b c`, `anvil_factor_comm` `∀a b c`, and
  `anvil_factor_fold` `∀x`) over raw bytes. When `cert.kl` is present, also
  verifies per-target hop chains (`hopChain1` / `hopChain3`) via
  `hops1_chain_equiv` / `hops3_chain_equiv`.
- `atlas/integration/anvil_audit.sml` — audits every present target's theorem
  conclusion, zero hypotheses, zero axioms, and clean tag.
- `atlas/integration/AnvilPacketScript.sml` — universal HOL4 K14 verifier for
  `examples/packet.shen` (`handle-frame`) over raw bytes, modeling
  ShenOSKernel `sys.kl`'s `append` via `sys_append_edefun` and proving
  `anvil_packet_handle_frame` for all proper first-order KLambda lists
  (`∀xs. EVERY fo_val xs ⇒ ...`), including dead-branch elimination and exact
  empty-list `Error (XPrim PHd)` parity. When `cert.kl` is present, also
  verifies the 1-hop `sc` chain endpoints (`anvil_packet_hops_ok`).
- `atlas/integration/anvil_packet_audit.sml` — audits
  `AnvilPacket.anvil_packet_handle_frame` conclusion, zero hypotheses, zero
  axioms, and clean tag.
- `scripts/anvil-hol` — generates the self-contained string-aware
  `AnvilParseScript.sml` (including `str_token_ok`), copies `cert.kl` when
  present, dispatches to `AnvilPacketScript.sml` when `handle-frame` is in
  `certificate.json` targets (otherwise `AnvilFactorScript.sml`), and runs
  HOL4 K14 replay + per-target single-function negative mutation tests
  (`PASS changed residual rejected (<fn>)`).
- `tests/anvil_bundle.py` — unit & negative mutation tests for
  `scripts/anvil-check.py` (including `entry.kl`, `cert.kl`, `(fn eval-kl)`,
  and backslash-terminated Shen strings).
