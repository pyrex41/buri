# Búri

Búri takes executable specifications, generates specialized programs with
[Atlas](docs/ATLAS.md), and uses HOL4 to prove what the generated code does.
The long-term goal is to carry that proof through [Shen-JIT v0.21](ports/shen-jit/v021.lock.json)
to actual RV64GC execution, including the runtime and bootstrap.

**HOL4 proves the affine and recursive expression examples for every
mathematical integer input.** These results apply to Búri’s KLambda model.
The end-to-end machine-code proof remains open.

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
make atlas-prove  # replay both examples and verify the expression bundle
```

HOL4 reads the exact specification and generated KLambda bytes and proves
that both return `3*x + 2` for **every mathematical integer x** under the
[model’s execution conditions](docs/ATLAS.md#what-hol4-establishes).
The default proof run also verifies all five emitted functions from the
[recursive interpreter](atlas/examples/expression.atlas). It checks the
serialized residual rows against the complete decoded program. See the [Atlas guide](docs/ATLAS.md)
to check a particular bundle or change the coefficients.

## Evidence by layer

| Layer | Established | Still open |
| --- | --- | --- |
| Atlas checker | [32 v18 targets and five source links](docs/ATLAS.md#rebuild-the-imported-proofs), plus modeled checker acceptance for formal online outputs | Connect the serialized program and proof to those formal data |
| Generated programs | All-integer instance proofs, [two archived driver replays](docs/ATLAS.md) and a reusable row-to-code check | General soundness of the serialized specialization derivation |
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
| What is proved, tested or assumed right now | [STATUS](docs/STATUS.md), [TRUST](docs/TRUST.md) |
| The Shen/JIT track: scope, claim, results | [SHEN-JIT](docs/SHEN-JIT.md), [spikes/GATE.md](spikes/GATE.md) |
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
