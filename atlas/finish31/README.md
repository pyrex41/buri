# Exact self-application and all three projections

The active manifest is manifest/v18/targets.json. The audit checks all 32 conclusions in a new HOL process. The central result is Atlas31.three_projections. See results/kernel.log for the printed theorem.

## What the execution guarantee says

Let S be the unique residual table selected from specOnline. For every allocationWF binary interpreter i and every program datum p, HOL4 establishes the following chain.

| Stage | Artifact | Execution guarantee |
|---|---|---|
| F3 | g = S(specSelf, specSelf) | Evaluating g on i returns the compiler c with its certificate. |
| F2 | c = S(specSelf, i) | Evaluating c on p returns the residual r with its certificate. |
| F1 | r = S(i, p) | For every x, running r on x has the same observations as running i on p and x. |

The theorem requires specCheck at all three stages and residualWF on all three tables. Its only premise is specInterpreter i. The first projection uses the complete dialogue and prefix observations of #29. No self-application hypothesis, precomputed compiler, or fallback is supplied.

emits31 c p r d evaluates the residual c with the one-element argument list [p]. The result must be OK on the exact encoded triple of rootKey p, r and d, with an empty event log. outcome30 requires that all sufficiently large clocks return this observation and that every completed clock agrees. The definition does not consult specOnline, specS, or specCheck. specProduces existentially hides d. The stronger exact_certified_production theorem proves that the returned table and certificate are uniquely equal to the pair from direct specialization. This equality is on HOL data, before printing, file serialization, or host compilation.

## How the bridge works

1. input.py uses the existing importer vocabulary to encode the 56 definitions of results/allocation/out/online.core. The build compares these rows with the pinned input. It separately checks the literal from the historical allocation generator embedding. HOL computes publicO acceptance and proves specSelf equals that literal.
2. bridge.sml adapts the existing Clock and Bridge proof to the sparse function numbers of srcJ. Every function lookup is computed from the actual source reader. Recursive references use the matching function's induction hypothesis. Each synthesized body equation must match the shallow onlineV3 body under kernel-checked conversions. One simultaneous induction on depth proves normal for all 56 functions. The exported main equation is self_execution.
3. driver_bundle_execution converts the eventual successful shallow run from specOnline to a stable deep run with the same bundle. The frozen checker and the timing results used for #29 transfer the observation to execution of the specialized driver. unique_returned_artifacts excludes alternative completed bundles.
4. Instantiating this result at specSelf gives F3. Ordinary interpreter instantiation gives F2. Composition with #30 gives three_projections.

## Manifest correction

The v17 statements required specWF on the emitted compiler and generator. That predicate requires symbol-named source rows. An emitted table ends with a structured dispatch key. HOL proves old_second_false and old_third_false, and the audit compares their conclusions with the exact negations of the v17 statements. Only the two output predicates change to the same residualWF used by #30. The source check on specSelf, input quantifiers and production conclusions remain. certBound and the existing driver are unchanged.

## Replay

From an extracted Atlas directory with a full HOL4 installation on PATH run

```sh
sha256sum -c SHA256SUMS
./finish27/bootstrap
./finish31/run
```

With the prior dependencies built, run ./finish31/run directly. The recorded build reused the earlier theories in hol/build and hol/dev with ATLAS_HOL_BUILD=hol/dev. It did not rerun the entire bootstrap. The reload script builds the additional earlier theories needed for the full manifest audit. The audit compares every conclusion with the parsed manifest term, checks for local axioms, extra hypotheses and unexpected theorem tags, and requires closed statements for #27–32. Earlier schematic variables are preserved exactly.

The independent live runs used Shen/JIT v0.21 with JIT_ROOT set to the directory containing build/shen-jit.

```sh
python3 audit27/live.py
./contracts-live
./allocation-live
```

## Remaining trust boundary

The proof starts with parsed HOL data and ends at linked evalK. The input checks and live byte comparisons give regression evidence for the surrounding tools. They do not prove the host parser, execution of alloc.source by Shen/JIT, correspondence of the emitting backend to linkO, or the native runtime. A general executable decision procedure for the HOL specCheck proposition is also outstanding. These obligations sit outside the 32 statements.
