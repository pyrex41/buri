# ANVIL fit for Búri

Source inspection of pyrex41/ANVIL at a17782c. No Búri proof runs yet.
The statement review gate in docs/HOL4-MIGRATION.md still applies.

## What to reuse

* tools/anvil-planner.shen records facts with IDs, dependencies, base
  premises and a rule label. anvil.auto-plan-kb computes reachability
  from the goal, builds premise slices, then passes steps to
  plan.execute-tarver-plan. Capture the data before execution. The trace
  may omit rewrite positions, substitutions and equality explanations.
  Where a step is underspecified, ask HOL4 to reconstruct it from the
  named premises under a bound. Leave the goal open on failure.
* tools/anvil-plan.shen exposes plan.induct-nat. It constructs a schema
  for the THORN knowledge base. HOL4 must instead instantiate its own
  induction theorem, produce the base and step subgoals, and verify
  the scope of every hypothesis. Never import an induction axiom.
* tools/anvil-verify.shen contains structural list induction and
  equational search. The planner is useful for proposing intermediate
  terms. HOL4 owns datatype exhaustiveness, freshness and congruence.

## First comparisons after review

| Source ID | Candidate experiment | Required check |
|---|---|---|
| Arithmetic.nadd_standard | Peano induction | Reconstruct both cases using HOL natural induction |
| Arithmetic.compiler_continuation | Rewrites in each expression constructor | Generalize both continuation and stack before induction |
| Equality.check_sound_under_rules | Case splitting on checker results | Preserve the rule-validity hypothesis and arbitrary interpretation |
| Wire.read_complete | Search for arithmetic and list lemmas | Check height and fuel inequalities explicitly |
| Lambda.Lexical.fuel_step | Split returned, raised and exhausted results | Preserve evaluation order and closure environment |

The last four require custom datatype or nested case handling. Their
coverage is unknown. Compare against plain HOL4 under equal CPU and memory
budgets, recording per-goal digest, replay status, wall time and evidence
size. Include a false continuation rewrite, malformed certificate, dropped
case and wrong dependency as negative controls. Require fresh replay with
ANVIL unavailable. Do not use proposed rewrites to change source semantics.

## Synthetic reconstruction check

Run `scripts/check-replay` with a sibling ANVIL build or set
`ANVIL_PROVER` to its trusted prover executable. The Shen fixture calls
the case planner and slices its reachable steps. The runner checks that the
single emitted record matches the saved fixture. Use
`scripts/check-replay --offline` for fresh HOL4 replay without ANVIL.

The supported slice contains one implication and one fact over two fixed
atoms. HOL4 parses bounded data, applies MP, discharges the two specified
hypotheses, and checks the exact conclusion and empty assumption list.
The banner is inert. Five mutations exercise result, premise, record count,
syntax and size. This checks the transport and a single inference only.
General proof graphs, induction, case reconstruction and Búri goals remain
pending statement review. The fixture supplies the implication explicitly.

## Shen proof assistant and CoST

Use [Mark Tarver's CoST](https://shenlanguage.org/CoST.html) workflow.
An agent proposes a plan or asks ANVIL to find one. Shen checks Tarver's
plan datatype against the original premises and goal. THORN attempts
each selected step. Retain the plan and the cumulative transcript for
interactive proof development even when HOL4 lacks a corresponding rule.

The tested integration uses the prover in a sibling pyrex41/ANVIL checkout
at c2d66ca825cccc141c7083f631d52755366b4a5aec. Set ANVIL_PROVER to an
absolute executable path for another build. Every run prints a fresh
artifact directory under _build. The prover digest identifies the observed
executable. It does not certify a build from the source commit.

* `scripts/check-cost --shen-only` records plan.log, proof.txt and hashes.
  The control has a well-typed plan but an insufficient premise. THORN must
  fail it. A partial prf.txt is diagnostic only.
* `scripts/check-cost` also emits supported slices as inert hints. HOL4
  reconstructs steps by SYM, TRANS and MP and checks the exact closed
  conclusion. HOL4 derives symmetry and transitivity directly. All task hypotheses are discharged and all variables generalized.
* `scripts/check-cost --offline` needs only HOL4 and the saved hint file.
  Seventeen mutations test the HOL4 boundary. This mode makes no fresh claim
  about THORN or ANVIL.

The synthetic theorem is universally quantified over natural numbers a, b,
c and predicate p. From a = b, b = c and (a = c implies p c), derive p c.
ANVIL discovers the intermediate equality. A second task renames the
variables and predicate, reorders premises and reverses the first equality.
ANVIL supplies an extra symmetry step. The test harness selects the expected
closed formula independently of the hint stream. HOL4 extracts the typed
hypotheses from that formula and checks each named symbol against the task.
Translation covers these three rule shapes over variables of type num and
a unary predicate. The earlier
single-step fixture tests raw planner output without THORN certification.

### Synthetic induction

The third task starts with seed 0, promotion from seed n to p n and
advancement from p n to seed (SUC n). The expected HOL4 conclusion is
p n for every natural n. Shen generates two branches. The CoST plan ends
at the successor step, and THORN checks both branches. ANVIL c2d66ca8 keeps its
single-database guard across reloads. The earlier reset could wrap the
query handler in itself and fail on consecutive slices without equality.
The induction test now uses just the three task premises in both systems.

Each branch names its premise indices in the fixed task signature and
its natural-number substitutions. The hint parser accepts only the declared
predicates and three term forms. Each derived branch must match the
corresponding premise of the specialized HOL4 induction theorem. HOL4 specializes
the premises, builds the base and successor derivations, discharges the
induction hypothesis, and applies numTheory.INDUCTION. It checks the
generalized closed result. This exercises one induction pattern. Automatic
induction selection and arbitrary typed predicates remain open.

After G1, use Shen plans on real obligations. Keep task-specific premises,
substitutions, type instances, choices of induction principle and dependency
IDs explicit. Record search failures separately from rejected replay.
Unsupported translations remain open. Replay must check the original HOL4
goal independently of the transcript or a search verdict.

### Conditional rewrite planning in Shen

Load `shen/typed-proof.shen` and call
`(buri.tp-plan-root-rewrite Id Rule Args Target Env)`.
The planner specializes leading quantifiers in order and matches the
left side of a forward equality against the entire target up to binder
renaming. A result of the form
`[candidate Id Args Target Right Conditions]` keeps every implication
premise, even duplicates. The source rule and its environment must be
retained by the caller. The planner refuses capture and ill-typed
specializations. Rename conflicting binders before retrying.

The candidate is untrusted. The identifier does not authenticate a rule,
and types on constants have no independent signature check at this stage.
HOL4 reconstruction must retrieve the exact theorem, recheck the
instantiations, discharge every premise and compare the final conclusion
and assumptions. The planner cannot authorize proof acceptance.

## Ten-way discovery trial

Run `make cost-wave` for ten parallel ANVIL/THORN jobs. Each has a separate
directory, transcript and 60-second subprocess timeout. The checker replays
the resulting inert steps in a fresh HOL4 theory. Run `make cost-wave-offline`
to replay the checked-in plans with no prover. Each command prints the
directory containing the log, input fingerprints and results.

The targets are synthetic universally quantified propositions about equality,
function congruence and transport of predicates. The Shen planner works on
instances with symbolic names and supplied equality rules. Cases 5 and 6
supply a specialized congruence conditional because the general rule stalled.
HOL4 derives congruence with AP_TERM. Predicate transport uses AP_TERM and
EQ_MP. The checker starts with the exact implication premises, derives the
target, discharges those premises and generalizes the variables. It rejects
unrecognized instructions, open assumptions, nonempty tags and changed
conclusions. It never uses METIS or treats search rules as axioms.

In the first agent run, Luna produced nine independently replayable tactic
plans and Astra Low supplied the tenth. One Luna run reported a failed
replay despite leaving a valid plan. Several searches addressed a different
proposition. The uniform Shen search above is a separate coordinator run.
It measures what a prepared worker can do on this family. It does not
measure autonomous success on arbitrary Búri obligations.

For future batches assign at most ten isolated packets to Luna
(gpt-6-luna high) for code generation, proof authoring and repairs. Use Astra
(gpt-6.3-astra low) only for independent review, advice and strategy. Compare
the search input to the packet before crediting discovery. Keep failed
attempts and separate tactic fallbacks from direct reconstruction. Before G1
use only translation and review for historical packets. Never infer a G1
decision from a batch.

### Wave 20 handoff

The 72 remaining packets at b849cf70 cover 246 distinct statements. Each
passed a fresh packet statement check. The inert comparisons and original
binding digests in wave20.json are preliminary. Reviewers lacked imported
definitions in some packets, including EquationBridge, NativeOutput and
WireTests. Regenerate packets for further work. Review exports now include
the transitive Buri source references recorded in the historical objects.

The next ten modules added 65 typed statements. Separate Astra Low source
reviews found no discrepancies in ChezWord, SbclWord, EncoderScheme,
SourceReader, SbclA64 and Native. Review the positive denominator encoding
and signed bit operations again at parity. The other four modules contain
inert strings and spans. scripts/package-hol-strings.py checks their literal
packaging, including Rocq's left-associated products. No historical proof
was attempted and no comparison closes the G1 semantic review gate.

### Wave 21 handoff

Ten isolated translation assignments plus a shared pattern for 18 native
input modules produced 27 distinct modules and 184 additional statements.
All passed focused HOL4 builds. Separate Astra Low readers reviewed the
definitions and statements. The 18 input scripts preserve 52 binary chunks
in order and all source slices. Their program definitions leave normalization
to HOL4. Recheck the product associations in KLMetatheory and ObservedEncoder,
the computational equality decision in ChezNpReader, and the prefix parser
in JitFloat during semantic parity review. There is no FPU equivalence claim.
The 525 typed statements at this point all remain UNKNOWN.

### Wave 22 handoff

Ten further isolated assignments and three captured Chez inputs produced
99 additional typed statements. Independent source reviewers checked the
local statements and definitions. The byte review compared 32 definitions
across all seven literal packages. Keep the equality deciders, polymorphic
codomains and nested option results visible during semantic review.
At 624 typed statements, the proof gate remains closed.

### Wave 23 handoff

Ten modules contributed 128 typed statements. Independent readers compared
each script with the historical sources, including relocation bounds,
observer traces, the 43,741-bit encoder capture, and oracle premises.

Six proof-valued definitions previously absent from the packet inventory
now have separate typed goals. The five equality decisions require both
positive and negative branch correctness. The expression induction principle
requires a proof for every predicate, including its nested argument premise.
These additions bring the historical work inventory to 4,327, with 758
typed statements. Earlier review notes remain bound to their original IDs
and source revisions. Regenerate packets before assigning current work.

### Wave 24 handoff

The 188 additional typed statements include contract logic, KLambda
evaluation, admission and capture checks. Independent source review found
a possible mismatch between ZIP and Rocq combine on unequal lists. The
integrated ContractLogic uses KLWellFormed.combine throughout. Its joint
induction rules are HOL4 generated. The four named historical schemes need
separate correspondence review. The constructor program keeps the original
decode expression. Its defining equality alone cannot establish successful
decoding. Check the length and execution goals independently.

The 28 Chez grammars and 815 constructor signatures are historical scope.
No module in the 64-object JIT snapshot references Chez. Schedule KLPort
query recovery and the remaining JitBytecode semantics ahead of additional
historical port work. These modules are excluded by a filter that selects
only inspect_translation.

## Root-array request normalization

Run `make cost-request` with the ANVIL prover available to reproduce
`hol4/l3/vmrootrequestbridge/request.plan`. The Shen fixture asks CoST
for the transitive consequence of two equalities. The command retains the
THORN transcript, the generated step and hashes in a new build directory.
The three abstract names have a fixed interpretation in the HOL4 script.

| Name | HOL4 expression |
| --- | --- |
| a | `w2n (n2w (vmRootAllocationRequest021 cap) : word64)` |
| b | `vmRootAllocationRequest021 cap` |
| c | `16 * cap` |

The offline `make hol-l3-021` replay reads the pinned record as inert data.
The decoder supports one instruction, `TRANS a b c`. HOL4 supplies the
first equality from request exactness under the capacity invariant and
the second by unfolding the positive-capacity request definition. The
kernel's transitivity rule combines them. This replaces a repeated
arithmetic derivation in the proof script. HOL4 still handles the word
conversion, numeric inequalities and resource invariant. The plan gives
no evidence of allocator execution or success. The seven statement
fingerprints stay unchanged.
