# Replaying statement work

The baseline is the tree identified in queue.json. These files describe work
remaining. They confer no theorem status. No substantive HOL proof work or
ANVIL admission is enabled.

## Host

Run `scripts/bootstrap`, `scripts/bootstrap-hol4` and `make hol-pilot` on
Apple silicon. The second command restores HOL4 K.14 via the repository's
locked Nix input. The Make target builds the theories in fresh directories.
It checks closed Boolean terms and compares labels to source-bound Rocq
declarations. It also tests a continuation edit against the fingerprint
manifest. terms.json fingerprints HOL's parsed terms with theory-qualified
constants and type operators. Bound variables are indexed by position.
A second check rebuilds an edited theory and verifies that a changed
continuation affects the digest while alpha-renaming a binder does not.
These checks cannot decide whether a translation is faithful.

The current twenty module slices contain 150 universally quantified propositions and 31
ground goals. Twelve universal propositions range over environments for
specific Shen-Scheme outputs. No claim ranges over arbitrary Shen-Scheme
compiler output. The Equality and Normalize decision-bit correspondences are additional
open obligations. Rocq's section type is mapped to a HOL type parameter because
the supplied constants function already witnesses inhabitation at zero.
Arithmetic's stack alias is represented by a list of natural numbers.
Lambda.Lexical keeps the source module path in the IDs. The three Lambda Examples
are recorded by Rocq as def entries.

NativeValidation uses a tagged recursive task for the mutually recursive
decoders. Both wrappers preserve the original fuel, with recursive calls
spending one unit. Binding lists always recurse under Scheme. NoDup maps
to ALL_DISTINCT and Forall2 maps to LIST_REL. Byte order, injectivity and
decision procedures have additional open obligations. The 25 WireTests goals
are ground statements. They have not been executed as conformance tests.

The JitBytecode slice covers all five explicitly named symbol goals from
the historical model. It includes trie operations and models N with zero
and a binary positive datatype. The rest of the 1,440-line module is
untranslated. No downstream execution model may assume that slice is complete.

The Shen bridge exports inert HOL terms. The native capture runs before
loading the extra exporter so the compiler's fresh-name sequence is preserved.
Both the original transcript and the generated Rocq file must match before
Shen decodes the transcript and emits the HOL goals.

## Inventory

* `python3 scripts/hol-inventory.py` checks sources.json against tracked
  .v files. Character offsets index decoded source. Labels are lexical
  candidates and can miss generated, mutual or local declarations.
* core-818.jsonl and jit-818.jsonl are separate partial observations from
  Linux amd64 Coq 8.18.0. Each includes UNKNOWN rows. An object entry means
  a matching source and compiled object were observed. Raw .glob records
  use byte offsets. Reference lists are module-level. Query hashes bind
  output from scripts/rocq-queries. The lists do not establish full elaborated
  coverage, successful audit, independent replay or proof parity.
* On Linux amd64 run `make bootstrap` then `scripts/capture-rocq-inventory`
  in a fresh checkout with git, Python, make, patch, curl, CA certificates,
  GNU coreutils and dpkg installed. Inspect the reported inventory directory
  for failures. For the separate JIT subset copy rocq/*.v into _build/rocq
  in another checkout and use coqdep with logical root Buri, building the
  dependencies of Audit_Jit.vo. Package via
  `python3 scripts/package-rocq-index.py "$PWD"`. This 8.18 subset is
  distinct from the Rocq 9 JIT qualification lane.
* Do not combine counts across snapshots without deduplicating by qualified
  name and source identity. Missing assumptions, generated declarations,
  opaque dependencies and modules outside rocq/ require reconciliation.
  Preserve the original checks and qualification gates until independent
  review and replay are complete.

The additional audits-818.jsonl file records nine separately built audit
modules and fingerprints of their logs. The 324 closed-context lines agree
with the corresponding count files. Audit.v, Audit_Termination.v and
Audit_Jit.v remain incomplete in these attempts. The individual log checks
cannot substitute for the full gate or coqchk. The Arm 8.19 build exhausted
the 7 GiB model build limit while compiling armv9.v.

## Resuming

Run `python3 scripts/hol-queue.py` for one row per tracked .v file, or pass
one or more step names to filter. For example, `inspect_translation` shows
modules with query output whose known Buri references have typed candidates.
This is a scheduling hint. Check external imports, generated declarations,
instances and semantic dependencies before translating. The tool cannot
approve a statement or authorize proof work. All rows retain UNKNOWN.

## Runtime

`scripts/check-shen-jit-v021.sh` builds the host in a fresh temporary
checkout by default and checks a REPL result. The optional external binary
override does not establish binary provenance. See ports/shen-jit/v021 for
the reproducible RV64 build and QEMU tests. The legacy v0.6 binary remains a separate target.

## Independent statement review

At the Arithmetic source and target digests in arithmetic.sha256, the
reviewer found the nine goals aligned, including the arbitrary continuation
and stack. HOL uses num list for the stack alias. This leaves proof and
assumption auditing open.

CLPortCapture imports the guard theory. It binds the actual literal from
the pinned Rocq file. Admission concerns that single literal. Correctness
quantifies over all modeled values and has no admission premise in its
statement. The historical proof uses admission. Independent review found
the literal and both scopes aligned. Neither goal certifies CL execution
or establishes capture provenance. See cl-port-capture.sha256 and terms.json.

## Resuming the machine-code campaign

Run `python3 scripts/campaign.py` to check the G0–G8 work list and source
rows against the current inputs. For lexical scopes and byte ranges run
`python3 scripts/source-declarations.py --json > _build/declarations.json`.
Review module aliases, generated names and section parameters against
elaboration. The lexical output alone cannot establish completeness.

Edit task progress in campaign.json. Use open, active, blocked, review or
observed. An observation requires separate review, replay data and artifact
digests. No state implies theorem validity. After input changes inspect the
diff and run `python3 scripts/campaign.py --refresh`. This conservatively
reopens the entire list and retains prior non-open observations in history.
The G1 proof gate stays closed pending explicit independent review.

## Declaration work queue

Run `python3 scripts/declaration-queue.py --summary` or redirect its default
JSONL output to a fresh local file. Span ends from glob are inclusive byte
indices. Name equality is diagnostic because generated schemes reuse their
inductive's span. Section variables and local definitions still require
elaborator inspection. Unmapped definitions can include propositions.
Audit-only modules get separate rows even with zero declarations.

The harness-818.jsonl observation is from pinned Linux Coq 8.18 with
`tests/shen-jit/JitDiffLib.v` copied into a clean _build/rocq beside
JitFloat.v and JitBytecode.v. Compile these three in that order using
`scripts/rocq coqc -Q _build/rocq Buri _build/rocq/MODULE.v`, then run
`scripts/rocq-queries JitDiffLib` and extract that path from
`python3 scripts/package-rocq-index.py "$PWD"`. The differential harness
is test infrastructure. Its compilation says nothing about runtime results.

## Architecture layout data

`make hol-layouts` regenerates the pinned Chez and SBCL data, compares
the Rocq files and their compiled definition names, checks the HOL4
scripts byte for byte and builds both theories. These 403 signed integer
constants describe historical ARM captures. Agreement between sources
and images remains a separate obligation in each representation theory.

## Encoder and source link

The encoder goals use the complete fuel-indexed evaluator with separate
Stuck and Exhausted cases. The lookup helper represents nth_error.
The renderer uses explicit octets with little-endian bit fields and maps
strings into Wire.wstr. Formal ASCII correspondence is pending. The source
theory embeds the 671 pinned ASCII bytes of shen/wire.shen as an inert HOL
string. The three source goals include exact equality to the renderer.
A digest match establishes input identity only. No goal has been proved.

## Observation

The 25 propositions quantify over arbitrary state, value and error types
where applicable. The final ten use only the deterministic, final-inert
and final-unique hypotheses retained by the elaborator. In particular
wrong_excludes_divergence requires determinism alone. Strict refinement
and the resource-relaxed relation remain distinct.

Text is a list of natural code points, time and exit values are signed.
Independent review flagged the use of indexed event streams and the
union of post-fixed relations for silent and reactive infinite execution.
Establish the stream and coinduction correspondences before approving
parity. No assertion of productivity follows from this representation.

## KLambda syntax and values

The six syntax goals include a ground check on the 36 ordinary primitives
and ten special forms. The eight value goals include the proof-valued
Fixpoint value_rect' identified in proof-definitions.json. Check the
remaining definitions for similar embedded proof obligations. Indices
from nat and N use HOL num. The host ASCII mapping and NoDup to
ALL_DISTINCT correspondence require review. Numeric division takes the
integer quotient only when the divisor is nonzero and the remainder is
zero. Review negative operands explicitly. The mutual positive predicates
vok, vok_env and vok_args must be related to the source nested folds.

## Encoder examples and byte domain

The ten EncoderTests goals retain the fuel, branch order, atom tags and
failure results from the ground examples. ByteDomain follows the recursive
equations of Init.Nat.div2 in Rocq 8.18. Review of the two quantified goals
identified the remaining need to relate nat_of_ascii to octet and the source
string representation to wstr. Neither goal establishes host division
correctness.

## Supplemental captures

Use `python3 scripts/recover-index.py CORE_ROOT JIT_ROOT > _build/fresh.jsonl`
on the pinned 8.18 builds. Compare the result with recovery-818.jsonl before
replacing it. The packager verifies query manifests, source and staged bytes.
The merge retains existing records, adds missing objects or query captures
and stops for conflicting declaration lists. Query hashes record capture
only. Assumption review and semantic correspondence are separate tasks.

The 8.18 build of JitFrontCopyFold loads migration/list-818.v.in via
coqc -l. Its parsing aliases resolve length_rev and length_app to the
existing rev_length and app_length library lemmas. The unmodified source
failed at line 894 without that prelude. The recovery object uses the
prelude and unchanged historical source. The scratch copy with renamed
lemmas is excluded. A compiled object alone does not establish that the
whole proof suite or assumption audit passed.

See [distributing work](WORK.md) for proof packets, deferred items and optional meta-spec resources.

## KLambda execution and preservation

`make hol-kl-semantics` builds the parser, primitive rules and control
machine together. This source module defines the transition relation and
has no historical theorem declarations. The 18 evaluation probes exercise
specific branches only. The parser computes a bound from the input tree.
A general correspondence argument must show that the bound suffices for
every recursive argument and clause, including malformed data.

`make hol-kl-well-formed` checks 25 preservation statements against the
captured Rocq declaration list. Check the section hypothesis profile_ok
only where the elaborated constant actually takes it. The IO branches
quantify over every response. The combine helper truncates to the shorter
list. The call transition uses ZIP only after checking the available
argument count. Review these list correspondences and the nested value
invariant before sign-off.

`make hol-encoder-names` checks six statements about name resolution and
evaluation. The port shares the wire string type and existing Resolve and
Encoder lookups. At zero fuel even a literal yields Exhausted. The type
checks do not establish these semantic correspondences.
