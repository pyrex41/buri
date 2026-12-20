# L3 review attribution

`migration/l3-review.json` supplements the L3 goal inventory with per-theory
review attribution. It binds each reviewed conclusion to its typed-term digest
and to the exact local SML model closure. The checker reads only this checkout's
manifest, `migration/l3-021.json`, and model files. It uses Python's standard
library and does not consult Git history or sibling workspaces.

Run the checker and tests with:

```sh
python3 scripts/l3-review.py
python3 -m unittest tests/l3_review.py -v
```

The records identify reviewers and review stage only:

- `L3VMRootFast021`: kt1, pre-replay review; its three goals remain in the
  draft packet and are marked `draft-pending-inventory`.
- `L3VmRootResources021`: qe61d, theory review.
- `L3VmRootImageAll021`: qe61b, theory review.
- `L3OverflowRoot021`: kt1, post-proof audit.

For the three inventory-backed theories, each recorded typed-term digest must
match both its exact conclusion digest in `l3-021.json` and the local model
closure recorded in the sidecar. The fast draft goals are not claimed as
inventory conclusions; their exact reviewed term digests and draft model files
are bound while they await inventory integration.

The sidecar preserves the historical review attribution from `aab92be` only
for its two original goals and ten model hashes. The checker verifies the
canonical hash of the complete historical review object. It counts a
historical goal as unchanged only when its current inventory digest matches
the pinned historical digest. Attribution outside that historical scope and
the four explicit records is `UNKNOWN`. This artifact records attribution
and byte bindings. It does not validate proofs or make a theorem-validity
judgment.
