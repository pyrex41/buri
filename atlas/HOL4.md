# HOL4 replay for Atlas

Run `./hol-check` from this directory with Bash, Python 3.11+, sha256sum and a built HOL4 on PATH. Tested with Trindemossen 2 on Poly/ML 5.7.1. The HOL source archive used here had SHA-256 2393126040c9739e4d82ebbc435f054fca9626f7d528e3c4191a7dfc24e19d84. No dependency on buri. The release includes all input programs and certificates. You can replay without a Shen executable, Erlang, Lean or network access.

## What gets proved

The general statement in `hol/SpecializeScript.sml` is

```
∀p q i j s R. accepts p q i j s R ⇒
  ∀n d. run q n j [d] unused = run p n i [s;d] unused
```

Here p is the source program, q its specialization at s, i and j their entry points. The residual takes a single dynamic datum d. A program is a functional from a recursive call oracle to a new oracle. Depth zero times out, and each successor unfolds the program once. The bound measures nested named calls, with the same depth available to siblings. A callback captures its defining environment and oracle. Each result includes an ordered effect list and a status carrying a value, a fault or timeout. Equality holds at every natural depth. The observations_sound corollary covers any function of this entire stream, including perpetual timeout and existence of a finite result.

The certificate proposes a relation R between two call oracles. HOL4 requires three proofs.

1. At depth zero every proposed equation holds.
2. For arbitrary oracles satisfying R, unfolding both programs preserves R.
3. The relation entails the entry equation for exactly the requested static input and every dynamic argument.

Induction gives the result even for mutually recursive residual functions. The second obligation is the expensive one. There is no premise requiring a correct optimizer or termination of its search. A failed search or rejected artifact gives no theorem.

## How replay works

The front end first runs the existing structural validator, including canonical KLambda and Shen wrapper checks. The importer separately reads the serialized core definitions and residual .kl bodies. It maps names to paths through balanced dispatch trees, gives symbols stable integer IDs across stages, and embeds strict argument evaluation using bind. The .json maps and .data proof inputs are regenerated under hol/build. They are intermediate files. Read the generated AtlasReplayScript.sml to inspect the exact invocation.

For each certificate row, every hole becomes a universally quantified datum. Shapes become constructor patterns with fresh independent holes. Static arguments occur on the source side and disappear on the target side. For example, a pair with known first component and unknown tail becomes Cell (Num 1) w. The row must hold for every w. The callback slot is universally quantified where present.

The SML checker in hol/Replay.sml constructs the conjunction of these equations. It unfolds the actual definitions, normalizes primitives, projections, branches and monadic binds with HOL conversions, then rewrites residual calls using only equations cited by the row. A recursive call with the wrong input shape cannot use that equation. The two sides must agree by kernel inference. The checker discharges the induction hypothesis, proves the root and zero cases and applies specialization_sound. It checks that saved results are closed and permits only the ordinary HOL dependency on loaded theories. As usual, use a trusted HOL installation and rebuild from source.

## Three projections

| Artifact | Source program | Fixed argument | Remaining input |
|---|---|---|---|
| Generator, F3 | Online supercompiler | Its own core syntax | A program |
| System compiler, F2 | Same online supercompiler | Atlas system syntax | Deployment configuration |
| Member, F1 | Atlas system | Deployment configuration | Runtime frame |

The system here is a configurable executable program. F1 specializes it directly. The same theorem also applies to an interpreter specialized to an object program. The two higher stages share one HOL definition of the online program. All deployments share a definition of the Atlas source. Replay requires literal agreement of the repeated embeddings.

The theory exports an acceptance proof and an unconditional soundness theorem for each artifact. The three_projections theorem bundles the three equalities and is instantiated for every deployment member. For example, after running the checker, start hol in hol/build and evaluate

```sml
load "AtlasReplayTheory";
SpecializeTheory.specialization_sound;
AtlasReplayTheory.fast_1_sound;
AtlasReplayTheory.fast_1_projections;
```

The separate staged_execution theorem states a conditional pipeline result. It requires successful generation and compilation and a decoder connecting those output data to the checked programs. The executable tests compare direct specialization with staged generation. The later ./stage-check proof discharges generation and linking for these artifacts in the heap machine. See PIPELINE.md.

## Boundaries and reproduction

The importer is trusted for source correspondence. The proof is about the imported HOL programs. This importer uses integers with checked 62-bit arithmetic, tagged symbols, lists and a dedicated function slot for the notify callback, with immediate lambda application. It records perform requests and returns integer zero. See CLOCK.md for the per-definition correspondence proof to the executable heap evaluator. The theorem establishes no Raft safety invariant by itself. It also leaves the Shen expander, stage emitter, JIT, hardware and OS outside the proof. Connecting the heap evaluator to the full runtime remains open.

Run ./prepare and ./verify-projections profiles/fast.shen with the Shen toolchain to repeat direct comparisons. Repeat the latter for compat, hosts, five and seven. Run ./prove separately for the Lean protocol and Lynx Erlang checks, following PROOFS.md. To inspect negative coverage, hol/mutations.py bypasses the structural validator on purpose. The HOL checker must reject changed effects, a changed comparison, a changed deployment port and a false recursive assumption by equation mismatch. A parser exception or tool error fails that test.

## Release evidence

See results/hol-replay.log for the per-artifact counts and four deliberate rejections. The 23 certificates contain 4,395 equations. The generator contributes 1,709, the compiler 1,757 and the 21 Raft members 929. The regression log includes both direct comparisons for every profile, protocol cross-checks and the Lynx results. The source archive excludes generated HOL caches.
