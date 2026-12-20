# Handing a proof package to another agent

One ZIP is one assignment. Each package contains one to four fixed goals
from one module, their source files, an assignment, input hashes, a local
checker and a return directory. Packages with typed goals include the
theory inputs. Install the pinned HOL4 toolchain separately. No Git access
or Búri checkout is required on the worker.

## Dispatch

From a clean, fixed revision, generate a new output directory. Preserve its
index with the job assignments. Reusing a directory is refused.

```sh
python3 scripts/proof-package.py bundle --jit _build/jit-packages
python3 scripts/proof-package.py list --module JitBytecode
```

The JIT filter follows the historical JIT object graph, including shared
KLambda foundations. It excludes the synthetic demo. Omit `--jit` only for
a full migration export. Run `make jit-queue` before dispatch. The archive
includes waiting tasks for inventory completeness and does not establish
release correspondence.

Use the workers field of each index.json entry to schedule up to ten
independent packets. Use Luna (gpt-6-luna high) for code generation, proof
authoring and repairs. Use Astra (gpt-6.3-astra low) only for independent
review, advice and strategy. A repairer cannot approve their own changes.
Scheduling information stays outside the historical archive
and its return binding.

Use index.json to assign distinct archives. The digest identifies the ZIP
and the binding in each return identifies the exact task. A filename alone
does not identify a revision. Do not give a deferred item a proof budget
until its prerequisites are ready. Assign individual agents a time and
token budget independently of package size.

For a single unpacked assignment, run

```sh
python3 scripts/proof-package.py export JitBytecode-review-001 _build/worker-one
```

Send this prompt with an archive.

> Extract your assigned package. Read TASK.md and package.json. Work only
> on those IDs at the assigned stage. For a solve package, prove every
> goal and run the included replay. Keep the original assumptions, scope
> and order. If blocked, record the exact remaining goal and reusable
> partial work. Return only the three files in return/ and your test result.

## Stages

* **translate** locates the source declaration and historical proof.
  An agent drafts the corresponding definitions and statement.
* **review** includes the HOL4 statement and original theorem. The agent
  checks their correspondence and runs `python3 run.py check`.
* **solve** requires an independent G1 decision. Only the isolated
  two-goal demo is enabled today. The dispatcher fails closed if the
  campaign gate changes. Enabling historical solving requires a reviewed
  change to scheduling policy. No flag in a worker's return enables it.

New statements, tactics and reusable lemmas go through normal source
review. Return those changes as a separate patch. No received script,
theory object or executable is loaded by the receiver.

## Taking work back

From Búri, set HOL4_ROOT to the pinned installation. Pass a directory of
regular files. The example paths refer to a worker's extracted package.

```sh
export HOL4_ROOT="$PWD/.tools/hol4-k14"
python3 scripts/proof-package.py receive demo /path/to/demo/return
python3 scripts/proof-package.py replay demo
python3 scripts/proof-package.py receive JitBytecode-review-001 /path/to/return --partial
```

Partial results require notes. They are quarantined under
`_build/package-handoffs` by digest. Review them and record reusable results
in the [work notes](WORK.md). They never enter the proof registry.
A successful full return is stored in `proof-packages/NAME`. Review and
commit it. An identical return is idempotent. A different result cannot
overwrite the first. The repository includes an independently produced
demo return for fresh replay.

The integration process regenerates the package from local inputs, compares
the binding, builds in an empty directory and applies an allowlist of HOL4
tactics to the selected original terms. Each line contains an ID, a literal
tab and up to 64 tokens. Supported tokens are GEN, STRIP, CONJ, REFL, SIMP,
EVAL, DECIDE and METIS. THEN is an optional separator. Plans are data.
No external theorem names, proof objects or arbitrary ML are accepted.

The checker requires matching conclusions, closed terms, no hypotheses
and empty or HOL4 disk-only tags. Disk-only tags reflect dependencies
loaded from the local HOL4 installation. This assumes a trusted build of
the pinned tools and local sources. It does not provide the independent
bootstrap audit required for release. A replay does not certify source
correspondence or production machine code.

Run `make check-packages` for the partition tests, bad return cases,
negative HOL4 replays and the checked-in agent return.

## Shen-JIT v0.21 model reviews

```sh
python3 scripts/proof-package.py list --release
python3 scripts/proof-package.py bundle --release _build/release-reviews
python3 scripts/proof-package.py export Entry021-review-arithmetic _build/arith-review
HOL4_ROOT="$PWD/.tools/hol4-k14" python3 _build/arith-review/run.py check
```

The 17 disjoint review packages cover 42 open propositions. Reviewers
share an immutable theory and own only their assigned IDs. Review against
the pinned upstream Git blobs and [dispatch observations](../docs/shen-jit/dispatch.md).
Use the normal partial return flow for findings. The G1 gate remains closed.
Release packages are separate from historical migration totals and the demo.

## Derivation-dependent induction

The JitLowerKont, JitEmitKont, JitFrontD and ContractLogic translation
packets include elaborated Rocq types under `source/migration/scheme-types/`
and the transitive historical sources. Match every motive, proof argument,
branch and recursive hypothesis against the fully printed type. Record any
unmatched argument in the handoff. A closed historical signature leaves
HOL4 correspondence and proof status open.

Run `python3 scripts/scheme-types.py` to check the stored inventory. With
the pinned Linux Rocq 8.18 build objects in `_build/rocq`, add `--replay`
to compare fresh output byte for byte. Reserve `--write` for explicit
recapture and review all changes to the index and raw types together.

## Historical variant identities

The two [Islaris captures](../scripts/islaris-capture/README.md) reuse
logical instruction names. Bind their observations by source path and
object digest. In particular, identical query transcripts cannot identify
the build. The default examples and alternate trace instructions remain
distinct. The original eight Part B observations retain their own lane.

The [Linux process model capture](../scripts/lps-capture/README.md)
uses fully qualified module names for packets because several examples
have the same source filename. Each job binds the source, glob, object
and query hashes. The 41 recovered sources add 504 proof declarations.
Another 31 depend on unavailable historical artifacts. The ledger covers
the observed objects only. Proof status stays UNKNOWN.

## Additional historical records

The [AArch64 spike](../scripts/spike-capture/REPLAY.md) adds 22 named
proofs and eight anonymous goals. The existence of a decoder result is
weaker than successful decoding. Keep the printed assumptions attached.
The [image and probe observations](IMAGE-PROBE.md) include an aborted
decoder claim. Only the exported definition enters the probe inventory.
The 21 specialized lifting definitions in JitEmitCheck are proof jobs.

The recovery lane binds JitEmitCheck, JitEmitInv, JitEmitSim and JitFrontCopyFold to the actual
8.18 objects queried. All four differ from their earlier object hashes in
commit 814d4aa9. Source, glob and declaration lists matched. No replacement
query transcript is evidence about the earlier object bytes.

For the 31 outstanding process-model sources use the
[archive preflight](../scripts/lps-capture/README.md#missing-historical-inputs).
One other source still lacks an object.
Coq 8.18 cannot infer the unused existential binder in
`spikes/emitter-phase3/PeerSplit.v` at line 87. Explicitly annotating
the binder with `behavior Vs Xs` compiled in isolation. That candidate
has a different source hash and remains outside the historical ledger.
