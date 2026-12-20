For Entry021 reviews, inspect source/migration/entry-v021.json for the
release revision and expected blob hashes. Check those blobs in the pinned
Shen-JIT checkout. The package contains local models and observations.
It does not redistribute the upstream runtime. Report missing source access
as a review gap. Keep instruction fetch, memory, reachability, C semantics
and the local HOL4 proposition distinct in your handoff.

When present, source/review.json contains prior agent observations for
this packet, bound to the release manifest and exact term fingerprints.
Check each claim independently. A model_consistent verdict records the
reviewer's assessment of the local model only. It cannot authorize proof
work, establish production correspondence or discharge an obligation.
