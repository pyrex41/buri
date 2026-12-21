# Generation certificates for Atlas

The new HOL4 result connects two executions to the programs in the 4,395-equation heap replay. The output of each execution is a structured Nova program. The generated program contains keys, formal parameters, bodies, edge reasons and view annotations. Linking and printing are separate operations.

## Meaning of the result

For each of the 21 deployments, ChainTheory contains a closed pipeline theorem with the following shape. The actual theorem uses the concrete generated programs, static language datum, configuration and indices.

```
pipeline generator_KL 1688 language compiler_KL 1728 configuration
         member_KL memberEntry coreSystem 0
```

Expanding pipeline gives three facts.

1. The F3 generator run on the Atlas language builds the F2 system compiler.
2. That F2 compiler run on this particular configuration builds the F1 member.
3. For any runtime frame, initial world and completed observation, the member produces that observation exactly when the original system does on the configuration and frame.

The first two facts are positive execution results. Neither depends on assuming that generation terminates, that its output passes an equivalence test, or that the generated syntax equals the expected answer. For every initial machine world there is a finite threshold after which the complete raw result is fixed, with no additional perform events. The threshold may depend on the world. The separate only_output theorems exclude every different eventual raw value. The third fact retains the completed-observation boundary in CLOCK.md.

## How the stages connect

- **Concrete execution.** hol/Execute.sml uses the 45 actual atlasOnline function bodies. It builds proof rules by unfolding the definitions, instantiates them on concrete arguments and discharges primitive, conditional and recursive steps in HOL. Repeated subcalls can reuse theorems. The accelerated visited-key scan is derived from the loaded seen function. The evaluator receives the two static inputs from the accepted certificates. It checks the saved IR after computing the result.
- **Transport to the generated program.** The original call-depth specialization theorem equates the online computation and the generated function at every call depth. The machine correspondence theorem for that same generated function lifts its stable value to MachineTheory.evalK through goK. This proof reuses the verified simulation to avoid reducing the full heap evaluator independently at millions of syntax nodes.
- **Linking.** hol/Resolve.sml checks the complete definition table and every edge against ALOOKUP on the raw keys. Each binding must resolve to its own position. IntegrityTheory proves those keys are distinct. The linker checks the operators, argument spines, variables, lambdas and static quotes, with explicit rules for erasing views and edge reasons. It checks against the same IR constant used in the existing decodeK theorem. A separate theorem checks the preorder numbering of all closure sites on the decoded code.
- **Spelling.** StageFilesTheory computes the canonical KLambda definitions and the eval-kl wrappers from the certified machine terms. It uses a fixed vocabulary and the captured naming policy, including prefix, counter offset and entry. A fresh process reads the files with binary I/O and compares all bytes with the theorem literals, including line endings.
- **Composition.** ChainTheory uses kernel modus ponens on those same terms. The F3 output program and entry must be the F2 input program and entry. Each F2 configuration and F1 entry must match its certified system-equivalence theorem. Each release theorem includes its file equalities. The common compiler_files_and_build theorem contains the two large shared file pairs.

## Reproduction

Run from atlas using Bash, Python 3.11+ and HOL4 Trindemossen 2 with hol and Holmake on PATH.

```sh
sha256sum --quiet -c SHA256SUMS
./stage-check
```

The command starts with ./clock-check. It regenerates the proof inputs, replays both generation steps, checks linking and serialization, builds the composite theorems and reloads them in a fresh HOL process. Allow tens of minutes. The address proofs use pairwise key comparisons. Re-run ./hol/stage-audit to inspect an existing build. A separate live ./capture requires the Shen toolchain and compares emitted programs with direct specialization.

From hol/build use the following in hol. The main theorem contains a large language literal, so limit the interactive display depth.

```sml
load "ChainTheory";
Globals.max_print_depth := 14;
ChainTheory.fast_1_pipeline;
PipelineTheory.pipeline_def;
PipelineTheory.builds_def;
PipelineTheory.emits_def;
ChainTheory.compiler_only_output;
ChainTheory.fast_1_unique_keys;
IntegrityTheory.table_integrity;
```

## Remaining trust boundary

The proofs are specific to the shipped programs and configurations. The vocabulary, the mapping of source and deployment bytes into initial HOL data and the selection of the naming parameters remain external inputs. Returning IR and running the actual Shen printer are different operations. The rendering theorem checks the final files for these artifacts. It does not verify the implementation of gensym, the reader, the JIT, filesystem writes, native binaries or OTP. The source syntax used as static input is still imported. A general proof that the frontend produces the intended input from arbitrary Shen source remains open. The previously stated limitations on divergent traces, escaping closures and distributed safety still apply.
