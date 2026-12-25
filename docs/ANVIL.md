# ANVIL Proof-Carrying Bundle Integration (`anvil-buri-bundle-1`)

Búri verifies proof-carrying bundles emitted by `anvil forge --buri-bundle DIR`
over raw KLambda bytes (`spec.kl` and `residual.kl`), keeping ANVIL completely
outside the trusted computing base.

## Commands

- **Pre-proof integrity check** (SHA-256 digests + parenthesized KLambda check):
  ```sh
  make anvil-check BUNDLE=/path/to/bundle
  ```
- **Bundle checker & negative mutation tests**:
  ```sh
  make anvil-test
  ```
- **HOL4 K14 equivalence replay & negative mutation audit** (requires
  `HOL4_ROOT` / `.tools/hol4-k14/bin`):
  ```sh
  make anvil-prove BUNDLE=/path/to/bundle
  ```

## Files

- `scripts/anvil-check.py` — validates `anvil-buri-bundle-1` digest integrity
  and KLambda S-expression syntax before invoking HOL4.
- `atlas/integration/AnvilFactorScript.sml` — HOL4 K14 theorem proving
  `∀x. factorRun residual x = factorRun spec x` over raw bytes.
- `atlas/integration/anvil_audit.sml` — audits theorem conclusion, zero
  hypotheses, zero axioms, and rejects tampered `residual.kl`.
- `scripts/anvil-hol` — end-to-end HOL4 K14 replay + negative mutation test.
- `tests/anvil_bundle.py` — unit & negative mutation tests for
  `scripts/anvil-check.py`.
