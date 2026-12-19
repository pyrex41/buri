# Distributing statement and proof work

A work packet identifies a historical declaration. Translate and review
statements now. Keep proof discharge as a separate TODO until the independent
G1 decision. Deferring a proof never removes its statement or weakens the
release requirements. A bounded claim must retain its bounds. A ground
example must stay ground. Uncaptured modules and unresolved definitions
remain in the declaration queue outside this theorem list.

## Dispatch

Freeze one Búri revision and a shard count for a wave. Give each runtime a
distinct zero-based index and an isolated jj workspace at that revision.
Set a separate time and token budget in the runtime. The limit below counts
obligations, which can vary widely in cost.

```sh
python3 scripts/campaign.py
python3 scripts/proof-shards.py --summary
python3 scripts/proof-shards.py --shard 0/8 --state todo --independent --limit 3
python3 scripts/proof-shards.py --state deferred
python3 scripts/proof-shards.py --id Buri.Wire.Wire.read_complete
```

The same qualified name stays with the same shard under a fixed count.
Use `--after QUALIFIED_NAME` with the same revision, index and filters for
another batch. Recompute assignments when changing the count. Each line
is JSON. The source path and line locate the original statement and proof.
The HOL4 theory and term fingerprints appear only when mapped. Missing
proof dependencies are unknown. The module list tracks unresolved module
references. The explicit needs list records additional scheduling edges.
The independent filter excludes jobs with such edges. It says nothing
about mathematical independence. Candidates do not satisfy dependencies.

## Agent handoff

> Work only on the assigned IDs and owned files. Verify the source and
> goal fingerprints. Review hypotheses, quantifiers, induction variables,
> failure cases and evaluation order. Locate prior proofs. Record precise
> reusable lemmas and missing correspondences. Leave bounded proof work
> deferred when the budget runs low. At G1 do not discharge Búri proofs.
> Return the note, changed files, tests, revision and remaining questions.
> A separate reviewer checks semantic correspondence.

Assign a single writer for shared theory files. Other agents return notes
or isolated proposals. To create or update a note, generate it outside
the watched directory first. Example for an existing certificate linkage

```sh
mkdir -p _build
id=Buri.Arithmetic.compiler_continuation
python3 scripts/proof-shards.py --id "$id" --template >_build/packet.json
```

Edit the packet and place it at `migration/work/$id.json`. Use one note
per ID. Keep the binding fixed. Set state to `todo`, `deferred`, `candidate`
or `counterexample_report`. Append a concise reason or handoff to attempts.
List prerequisite qualified IDs in needs. Add resources with kind, locator
and sha256. A repo: locator names a file relative to Búri. External locators
are inert references. Never include credentials or private source text.
A changed binding requires re-review. Preserve earlier notes in version
history. Run `make check-work` on the merged queue before dispatching another wave.

```sh
python3 tests/proof_shards.py
python3 scripts/proof-shards.py --summary
python3 scripts/declaration-queue.py --summary
```

No state in this file format can award a proof. Once G1 is independently
approved, update the dispatcher explicitly before enabling proof work.
Use [CoST](https://shenlanguage.org/CoST.html) for plan development.
Keep the premises of every step and its expected conclusion available to
the next agent. THORN transcripts and Shen plan checks support discovery.
Only matching closed HOL4 reconstruction can discharge a theorem.

## Optional proof resources

[migration/meta-resources.json](meta-resources.json) indexes selected
sources from pyrex41/meta-spec. On 19 December 2026 the local revision was
14 commits ahead of fetched main. The two revisions are pinned separately.
Use `python3 scripts/check-meta-resources.py ../meta-spec` to check both
sets of Git blobs without executing imported code. A clone with main alone
may lack the unpublished commits. The Búri queue works without that clone.

The Shen HOL checker and decoder use a different grammar. Compare their
statement binding, induction and counterexamples before adapting them.
The local segment composition lemmas require progress along all permitted
branches. The countdown result handles a finite schedule only. The search
catalogue indexes further resources. No external result is imported as a
HOL4 theorem.

For portable ZIP assignments and HOL4 return checks see [proof packages](PACKAGES.md).
