# Búri

Búri takes executable specifications, generates specialized programs with
[Atlas](docs/ATLAS.md), and uses HOL4 to prove what the generated code does.
The long-term goal is to carry that proof through [Shen-JIT v0.21](ports/shen-jit/v021.lock.json)
to actual RV64GC execution, including the runtime and bootstrap.

**Today the strongest generated-program result covers one affine example
in Búri’s KLambda model.** The end-to-end machine-code proof remains open.

## Generate and verify a program

The [affine specification](atlas/examples/affine.atlas) takes coefficients
and an integer. Fixing the coefficients to `(3 2)` produces this KLambda function.

```lisp
(defun atlas.main (x) (+ (* 3 x) 2))
```

With [Shen-JIT v0.21 and HOL4 K14 configured](docs/ATLAS.md#run-the-workflow), run

```sh
make atlas        # generate _build/atlas/generated or check an existing bundle
make atlas-check  # regenerate and compare every bundle file
make atlas-test   # run examples and reject malformed inputs and changed artifacts
make atlas-prove  # rebuild the affine proof in a fresh directory
```

HOL4 reads the exact specification and generated KLambda bytes and proves
that both return `3*x + 2` for **every mathematical integer x** under the
[model’s execution conditions](docs/ATLAS.md#what-hol4-establishes).
The default proof run generates its own bundle. See the [Atlas guide](docs/ATLAS.md)
to check a particular bundle or change the coefficients.

## Verify ANVIL proof-carrying bundles

Búri also checks untrusted bundles emitted by
[ANVIL](https://github.com/pyrex41/ANVIL) (`anvil forge --buri-bundle DIR`)
over raw KLambda bytes (`spec.kl`, `residual.kl`, `entry.kl`, and `cert.kl`).
With HOL4 K14 installed (`scripts/bootstrap-hol4`):

```sh
make anvil-check ANVIL_BUNDLE=/path/to/bundle   # digests, syntax, and KLambda allowlist
make anvil-test                                 # checker and negative mutation tests
make anvil-prove ANVIL_BUNDLE=/path/to/bundle   # HOL4 K14 proof + mutation rejection
```

Specialized universal proofs cover `factor`, `packet`, `tree`, and `futamura`,
and a generic prover handles arbitrary straight-line pure-integer targets
(arity 0–4). See [docs/ANVIL.md](docs/ANVIL.md).

## Evidence by layer

| Layer | Established | Still open |
| --- | --- | --- |
| Atlas checker | 14 HOL4 results for a fixed block of ten definitions | Link the installed checker to the general certificate contract |
| Generated programs | Affine proof and sampled execution of a [recursive interpreter](atlas/examples/expression.atlas) | General correspondence between the specification, certificate and emitted functions |
| ANVIL bundles | Universal HOL4 K14 equivalence proofs for `factor`, `packet`, `tree`, `futamura`, and generic pure-integer targets (arity 0–4) | General induction and loop simulation beyond the specialized suites |
| Production Shen-JIT | [Scoped RV64GC proofs](docs/STATUS.md#shen-jit-v021-on-rv64gc) tied to selected paths | Compiler coverage, runtime invariants, dynamic code and whole-system refinement |

Start with the [Atlas proof packages](docs/ATLAS-PLAN.md).
Follow the [production campaign](docs/SHEN-JIT-GOAL.md) and
[execution plan](docs/shen-jit/plan.md). The [earlier Phase 2 backlog](TODO.md)
records historical work on the lowerer.

## Historical regression suite

```sh
make bootstrap   # pinned historical toolchain under .tools/
make check       # Shen tests and historical proofs
make report      # historical evidence in _build/report.json
```

Rocq remains in use for historical replay and assumption audits.
Run the Atlas commands separately. See [BUILD](docs/BUILD.md) for the
older Shen/JIT comparison and platform requirements.

## Reading on

| To learn | Read |
|---|---|
| What Búri aims for and how it works | [OVERVIEW](docs/OVERVIEW.md) |
| Verifying ANVIL proof-carrying bundles | [ANVIL](docs/ANVIL.md) |
| What is proved, tested or assumed right now | [STATUS](docs/STATUS.md), [TRUST](docs/TRUST.md) |
| The Shen/JIT track: scope, claim, results | [SHEN-JIT](docs/SHEN-JIT.md), [spikes/GATE.md](spikes/GATE.md) |
| The Shen/0 `v0.23` value & layout proof track | [SHEN0](docs/SHEN0.md) |
| Decisions taken, word for word | [docs/decisions/](docs/decisions/) |
| The whole plan and its ledgers | [END-TO-END-PLAN](docs/END-TO-END-PLAN.md), [spec/](spec/) |
| How to work on it | [AGENTS.md](AGENTS.md) |

## Bugs found upstream

Writing precise semantics finds real bugs. Of nine filed, eight are fixed.

| Project | Fixed | Open |
|---|---|---|
| Shen-Scheme | [#46](https://github.com/tizoc/shen-scheme/issues/46), [#47](https://github.com/tizoc/shen-scheme/issues/47), [#48](https://github.com/tizoc/shen-scheme/issues/48) | |
| Shen-CL | [#68](https://github.com/Shen-Language/shen-cl/issues/68), [#69](https://github.com/Shen-Language/shen-cl/issues/69) | [#70](https://github.com/Shen-Language/shen-cl/issues/70) |
| shen-sources | [#118](https://github.com/Shen-Language/shen-sources/issues/118) | |
| Shen/JIT | [#1](https://github.com/tizoc/shen-jit/issues/1), [#12](https://github.com/tizoc/shen-jit/issues/12) | |

## License

Third-party licences for the pinned implementations are in [LICENSES/](LICENSES/).
