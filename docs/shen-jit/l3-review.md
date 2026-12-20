# L3 review attribution

`migration/l3-review.json` supplements the L3 goal inventory with reviewer
attribution and byte bindings. It records review stage and exact goal/model
sets. The checker uses this checkout's manifest, `migration/l3-021.json`, and
model files. It uses Python's standard library and does not consult Git
history or sibling workspaces.

Run the checker and tests with:

```sh
python3 scripts/l3-review.py
python3 tests/l3_review.py
```

Eleven explicit records cover three draft goals for `L3VMRootFast021` and
53 inventory goals. These include 19 Resources, ImageAll and OverflowRoot
goals and 34 goals reviewed before proof in seven subsequent packets.
The fast-path draft remains separate from inventory attribution.

| Reviewer | Pre-proof packet | Goals |
| --- | --- | ---: |
| image_advice63 | ResourceDiscipline | 8 |
| image_advice63 | GrowthArgs | 5 |
| image_advice63 | ZeroInit | 6 |
| image_advice63 | ReallocSuccess | 2 |
| strategy63 | ReallocFailureDraft | 2 |
| strategy63 | AllocatorEntryDraft | 4 |
| image_advice63 | RequestBridge | 7 |

Three independent post-proof semantic review batches by strategy63 are bound
to the complete `migration/l3-021.json` at baseline `661a5e82` with SHA-256
`cd2998a58c4467300bdb754eb82a1ee359d65fb51c79c9fa49cc7bcdfea686f7`. They
cover 82, 43, and 98 goals by complete theory. Their goal-set digests bind the
exact inventory goal IDs and conclusion hashes. Together they cover 223 goals
from that 244-goal inventory, excluding the two historically attributed goals
and the 19 goals in the original packet records. These records do not claim a
fresh replay.

A separate strategy63 pre-proof review binds all 10 caller-bounds goals to
review reference `46090680`. The batch records the exact goal-set digest and
full SML input closure.

The 398-file post-proof model closure is the full SML input set recorded by
the pinned inventory, including imported dependencies. The caller-bounds
record binds the current 401-file SML input closure, which adds its three
source files. Both baseline closures exclude the seven later packets listed above. The checker verifies each local input hash and each
closure count and digest, so omitted dependencies or source drift fail
validation.

The historical review attribution from `aab92be` remains limited to its two
original goals and ten model hashes. The checker pins the canonical hash of
the complete historical review object and counts a historical goal as
unchanged only when the current inventory digest still matches. Mismatches
remain unattributed. Other unspecified attribution is `UNKNOWN`.

The checker reports explicit-record and batch coverage separately, then
provides their non-overlapping sum as `inventory_reviewed`. It does not
validate proofs or make a theorem-validity judgment;
`proof_validity=NOT_EVALUATED`.
