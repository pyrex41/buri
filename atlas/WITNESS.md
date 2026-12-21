# Proof-producing Atlas

The live path starts at `./proof-live`. The same 56-function Shen program in
`base/online.shen` drives the source, itself and the generated compilers.
The proof travels with the residual through self-application. There is no
retry with the old optimizer or substitution of the input on failure.

## Reproduce

Run from this directory. Python 3.10+ suffices for archived replay.
Set JIT_ROOT to the Shen JIT 0.21 checkout containing build/shen-jit.
For HOL use the existing Trindemossen 2 setup described in HOL4.md.

| Command | Scope |
| --- | --- |
| `./verify-witness` | Independently reconstruct derivations from archived inputs and check the IR, certified calls, KL and Shen wrappers. Run four negative tests. |
| `./proof-live` | Generate F3, F2 and 21 F1 members, run closure demos and replay, compare with the release and publish successful outputs under hol/build/evidence. |
| `./witness-stress` | After proof-live, exercise a 16,385-row graph, a countdown specialized at 13,001 and a folded recursive call. |
| `./witness-check` | Live tests, prior theory prerequisites, all new HOL theories and theorem audit. |
| `./verify` | Recheck the separate previous release. |

The archive in results/witness contains the generated code, IR, proof trees,
row metadata, lexical symbol table, function paths and logs. The fast profile
lives under out. The other four directories are named after their profiles.
The original top-level out and build trees remain the baseline. Its prepare,
project, online-test and historical proof scripts explicitly use the frozen
program in proof/release.shen and its two-field exporter. Those old theorems
cover the old driver only.

## Read a proof

The return value is [entry rows proofs]. Each row carries its own witness
while it is on the completed list. The final traversal splits that list in
lockstep. The .proof file contains [atlas-v2 entry proofs]. Pair it by index
with the .ir rows and .cert keys. A .proof alone does not bind the code.
The v2 exporter rejects a missing proof vector or a length mismatch.

In out/site.core the true branch contains one lambda and the false branch
contains another. Specializing at false leaves only the second. The proof is

    (no lookup (origin (2 main) lookup))

The path starts with the original **core** definition and prepends lexical
child steps. Branch children are 0, 1, 2. A lambda body or effect payload
uses 0. Argument lists use one 1 per tail followed by a 0 for the head.
This survives branch deletion, traversal order and changes of specialization
key. It is relative to a fixed input core, after any frontend lifting.
The normal frontend still shares closed sites and pins captures.
An origin identifies code. Each capturing allocation keeps its own identity.
The split example calls mk with two static inputs. Its two origin paths
match, yet the returned closures are distinct and both remain callable.

## What HOL4 proves

* WorldBijection defines a partial bijection on observable handles. The
  equality instruction respects it through nested pairs. Installing related
  closures extends it under compatibility and persistence. Fresh addresses
  may differ and mapped sites may be reused. The relation on closure bodies
  is a parameter. Injective origin maps suffice for closed sites.
* OriginWorld replays the previous ordinal counterexample with actual heap
  states. At fuel 2 and 1 the results are Proc 2 and Proc 0. Their worlds
  correspond. Re-entering either closure returns its argument for every
  argument and every additional fuel amount. Issued.survivor_issued proves
  the driver emits the surviving path even for an arbitrary discarded arm.
* Producing, Issued, WorkProof and Derivations unfold the embedded onlineV2
  function tree. A wcalls conclusion gives a finite bound above which every
  driver clock yields the stated result. It does not fix a search budget.
* Derivations.synthesize constructs evidence for every proof-free driving
  derivation. replay_valid proves that the real drive or args routine issues
  the indicated pair. exact_row handles definition lookup. For these rules
  variable lookup, primitive reduction and enter are specified by their
  actual helper executions. This proves structural issuance. The Python
  checker independently recalculates branch facts, argument entailment,
  lexical paths and emitted expressions. It does not prove optimality or
  recompute whether each legal edge label was the search heuristic's choice.
* proof_producing_graph lifts this to a recursive worklist. Given a closed
  set containing the root, the finite frontier condition, and proof-free
  row derivations with matching child scans, main produces exactly the rows
  and corresponding justified trees. Every output row is in that set, keys
  are distinct and all reachable calls have targets. No input certificate
  or successful checker run is assumed.
* source_certificate discharges the generation conditions and proves
  validity, linkage and equivalence for arbitrary finite replay clients for
  AutoEscape.fragment. This is a single main, static true and a dynamic
  argument. It supports variables, effect requests, unary indirect calls,
  static conditionals and nested lambdas that preserve closedness. It does
  not quantify over all possible Shen programs.
* WitnessChain and WitnessProfiles check 7,641 projection equations across
  all five profiles in the shallow run semantics. The 21 chain theorems
  quantify over depths and dynamic inputs. These use the established
  specialization relation. They do not lift the new sidecar proof format
  through arbitrary Shen runtime execution. Independent replay also covers
  the six demo artifacts for a total of 7,950 equations.

## Remaining proof obligation at the witness release

See [TOTALITY.md](TOTALITY.md) for subsequent results and the counterexample.

Universal semantic validity still requires deriving the proof-free row and
frontier premises for all well-formed sources, proving each optimization
against a world-indexed simulation including indirect re-entry, and linking
the serialized artifacts and actual runtime to that semantics. The new heap
lemmas do not by themselves establish that simulation. No new runtime
correspondence claim depends on buri.
