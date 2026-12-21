# Atlas target 27

The current ledger is in `finish27/ledger.json`. The v14 manifest and the earlier conditional audit in `audit27` remain immutable historical inputs.

HOL4 exports `Atlas27Theory.worklist_produces_closed_graph`. Its conclusion is the exact proposition read from v14. The proof reuses the earlier tactic through `changed27`, before its conditional reduction. It never imports the 13 obligations as hypotheses.

## Proof

1. `execution.sml` inverts the actual calls embedded in onlineV3. It relates returned primitive results to computeE, including the successful guarded arithmetic path.
2. `views.sml` defines a relation for projection chains rooted in an environment lookup. An hd or tl step requires a known pair. The chain has an empty worklist scan and determines the exact inferred value in a visible environment. The materialization proof covers holes, literal replacement and nested views.
3. `induction.sml` proves generatedFacts27 simultaneously for expressions and argument lists by induction on proofK. A generated literal gives the source probe result. A generated view provides its pair, pattern and projection chain. The selected branch cases rely on the actual generated guard. A lowerK derivation alone would be insufficient.
4. `close.sml` uses these facts to discharge the fold, reachability, wiring and shape premises of the existing lowerK rules. The original graph proof then applies publicCloseO.
5. `result.sml` checks the theorem against the parsed manifest, exports it and combines it with publicRunsO to obtain public_total_graph. The latter requires only acceptance by publicO and proves existence and uniqueness of the modeled result for every static input, together with alignment and graph closure.

The source boundary is parsed definitions accepted by publicO. The theorem uses the embedded onlineV3 driver and the modeled linker linkO. The scope excludes a proof of the native Shen runtime, the correspondence of all registered frontend code with publicO, and emitted backend execution. Targets 28 through 32 remain open. In particular, 28 quantifies over raw specWF and uses specCheck.

## Replay

With HOL4 on PATH and the F14 dependencies built, run `./finish27/run`. For a clean archive, use `./finish27/bootstrap` with a full HOL4 installation including the integer, word and finite map libraries. The bootstrap prepares the original proof inputs and builds the required theories. It does not require Lynx, Maude or a live Shen installation. The final check loads the exported theorem in a new HOL session and compares it with the v14 goal, including the tag and hypothesis checks.

Live regression commands from the Atlas root are `JIT_ROOT=/path/to/repo python3 audit27/live.py` and `JIT_ROOT=/path/to/repo ./contracts-live`. The executable must be at `$JIT_ROOT/build/shen-jit`.

The recorded run used HOL4 01abca4c9a7ebc9bb974dcc0f73d76e405606f40, Poly/ML 5.7.1 and Shen/JIT v0.21 on Linux x86-64. The dependency build was split across two Holmake directories after a stalled job. A clean extraction reproduced the generated dependency sources and data byte for byte. The full single-directory bootstrap was not separately timed or replayed.
