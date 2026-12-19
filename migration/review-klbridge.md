# Independent KLBridge statement review

Reviewed against `rocq/KLBridge.v` and the HOL4 declarations in
`hol4/buriKLBridgeScript.sml` at revision b87e16b3.

## Result

All ten registered HOL4 propositions have the same quantifier structure and
conclusion as their Rocq counterparts, modulo the expected representation
changes (`None`/`NONE`, `Some`/`SOME`, `Cfg`/HOL4 record literals, and
`clos_refl_trans_1n`/the HOL4 `RTC` relation). No weakened premise, added
axiom, or narrowed language fragment was found in the statement text.

| goal | review |
|---|---|
| `tr_val_closure` | Definitional equality, matching the Rocq closure translation. |
| `lvl_eqb` | Singleton-name equality is stated as natural equality, matching `Nat.eqb`. |
| `lookup_unbound` | Empty name remains disjoint from all singleton translated levels. |
| `lookup_level` | Index and level arithmetic match the Rocq `nth_error` theorem. |
| `tau_step` | Same one-step prepend rule over the reflexive/transitive tau closure. |
| `tau_trans` | Same transitivity obligation. |
| `push_free` | Same unbounded-stack premise and resulting control/continuation/store record. |
| `throw_unwind` | Same non-trap-frame premise and one-frame unwind result. |
| `embed` | Same fuel-indexed Lambda evaluation implication, arbitrary continuation/store, and `+` lookup premise. |
| `embed_final` | Same terminating-evaluation premise and existential reachable final configuration. |

This is a semantic statement audit only. The HOL4 goals remain unproved and
must not be counted as migration proof parity. In particular, `embed` and
`embed_final` still require explicit HOL4 reconstruction and a later
independent replay. The review does not authorize opening substantive proof
dispatch before the campaign's G1 coverage and approval gate is satisfied.

## Evidence boundary

The comparison used source declarations and exact proposition text. It did
not rely on successful compilation, synthetic examples, or previous proof
cache output. Any future change to the imported KLambda control/value
definitions requires rerunning this review.
