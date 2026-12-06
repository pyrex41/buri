# Emit families and composition — DRAFT (paint)

Task `r3/paint-emit-families`, decision item 10 (per-family emit rules and their
composition, on the Fresh-repaired SMs). Status: **draft / paint — may not compile.**
Not compiled in the drafting checkout (no local Rocq 9.3; `scripts/rocq` looks for
`~/.opam/lps`), not wired into `scripts/check-shen-jit.sh` `FILES`, `Audit_Jit`, or
`rocq/_CoqProject`, and no measured or audited number is claimed for it.
`spec/obligations.json` was not edited; no axiom was added; nothing is committed.

## Where the families were found

Seven families, named identically in three places: the hooks `C_X` / `T_X` / `O_X`
of `JitEmitRel.Comp/CompT/CompOp`, the `sim_<X>_statement` definitions of
`JitEmitInv` (section "per family"), and the files `rocq/JitEmitRule<X>.v`:

| Family | Rule file | Hooks (value / test / operand) | Subject (from the rule file's header) |
| --- | --- | --- | --- |
| Eq | `rocq/JitEmitRuleEq.v` | `Rule_Eq` / `RuleT_Eq` / `RuleO_Eq` | `=` with any operands, beyond `C_prim`'s `pguard`; the `=` budget |
| Store | `rocq/JitEmitRuleStore.v` | `Rule_Store` / `RuleT_Store` / `RuleO_Store` | `value`/`set` on globals; `<-address`, `address->`, `absvector` on vectors |
| Prim | `rocq/JitEmitRulePrim.v` | `Rule_Prim` / `RuleT_Prim` / `RuleO_Prim` | remaining primitives stage 0 calls, `simple-error` and `error-to-string` included |
| DoFold | `rocq/JitEmitRuleDoFold.v` | `Rule_DoFold` / `RuleT_DoFold` / `RuleO_DoFold` | `(do X Y)` as value-X-then-Y; folded constant lists as one constant |
| Clo | `rocq/JitEmitRuleClo.v` | `Rule_Clo` / `RuleT_Clo` / `RuleO_Clo` | lambda/freeze closures: `IClosure`, `ICapture` loads, nested code bodies |
| App | `rocq/JitEmitRuleApp.v` | `Rule_App` / `RuleT_App` / `RuleO_App` | dynamic application: call-value/tail-call-value windows, thaw, apply-all |
| Trap | `rocq/JitEmitRuleTrap.v` | `Rule_Trap` / `RuleT_Trap` / `RuleO_Trap` | `trap-error`: push-handler, protected value, pop-handler, handler code at the label |

The simulation relations are the Fresh-repaired ones: `JitEmitInv.SMs` carries
`sm_fresh : Fresh m` (no heap key at or above `m_next` in use), and `SM`, `MS'`,
`Ends'`, `EndsSrc'` and the corrected `preservation'` / `call_preservation'` /
`call_preservation_src'` statements are over it. The pre-repair `*_v1` text is
refuted (`JitEmitSim.*_false`) and is not used here.

## What the draft states (`rocq/JitEmitFamilies.v`)

One rule per family, named `EmitRule_<X>`, defined as an alias of
`JitEmitInv.sim_<X>_statement` at explicit `(E, pt, sealed)`: for each judgement,
from a `Rule_<X>` derivation plus the same derivation over the IH-carrying
relations (`Rule_<X>_All` over `(Comp,SimC)`, `(CompT,SimT)`, `(CompOp,SimO)`,
`(CompOps,SimS)`, `(CompW,SimW)`, `(CompTA,SimA)`), the judgement simulates
(`SimC`/`SimT`/`SimO` towards `Out'` over the Fresh SMs). `AllEmitFamilies` is the
record bundling all seven.

### Hypothesis vs proved vs Admitted

| Family rule (`EmitRule_<X>`) | Status |
| --- | --- |
| Eq | **hypothesis** — alias of `sim_Eq_statement`; not proved here. (Its rule inductives are currently empty, so the statement is vacuous as written in `JitEmitInv`; that is not a proof of the family.) |
| Store | **hypothesis** — alias of `sim_Store_statement`; not proved here. |
| Prim | **hypothesis** — alias of `sim_Prim_statement`; not proved here. |
| DoFold | **hypothesis** — alias of `sim_DoFold_statement`; not proved here. |
| Clo | **hypothesis** — alias of `sim_Clo_statement`; not proved here. |
| App | **hypothesis** — alias of `sim_App_statement`; not proved here. |
| Trap | **hypothesis** — alias of `sim_Trap_statement`; not proved here. |

Proved (closed; hypothesis-in / hypothesis-out only, assuming the paint compiles):

- `emit_families_compose` — the seven `EmitRule_<X>` hypotheses bundle into `AllEmitFamilies` (trivial composition shape).
- `rule_<X>_of_all` (7) — projection back out.
- `hookC_<X>` / `hookT_<X>` / `hookO_<X>` (21) — hook dispatch: under `AllEmitFamilies`, a family's hook derivation (with its `_All` IH premise, as `JitEmitRel.Comp_ind'` hands it) simulates.
- `emit_families_preservation_of_sim`, `emit_families_call_preservation_of_sim` — from an explicitly assumed `sim'_statement` and `JitEmitSim.raise_resolve_statement`, via the already-proved `JitEmitSim.preservation'_of_sim'` / `call_preservation'_of_sim'`. The family bundle argument is unused there; these do **not** use the Admitted lemma below.

Admitted (exactly one, with a one-line gap above it in the file):

- `emit_families_compose_sim' : AllEmitFamilies -> sim'_statement` —
  gap: generic Ret cases blocked (slot-1 `EvalCtx`, `JitEmitSim.evalctx_slot1_void` /
  `ms'_slot1_frame`; `KD'_hbind` needs App at Ret) — not discharged by any family rule as stated.

## Not claimed

- No family is proved; no `EmitRule_<X>` is discharged.
- `sim'_statement`, `preservation'`, `call_preservation'` and
  `call_preservation_src'` over the corrected SMs remain UNKNOWN (as in
  `JitEmitSim`'s header), except as conditional implications above.
- Nothing about `lower.shen`'s output being accepted (that is `JitEmitCheck` /
  emit-check), nothing about the old (`*_v1`, refuted) statements, and no
  fake measurements: compile/audit status is UNKNOWN until run under Rocq 9.3
  with the JIT lane.

## Known paint risks (to check first when compiling)

- Section-variable arity after `JitEmitInv`'s `Section Inv` and `JitEmitSim`'s
  `Section Gen` close: e.g. `raise_resolve_statement` is drafted at `(E, pt)`
  (it does not mention `sealed`), while `sim'_statement` / `preservation'` are
  drafted at `(E, pt, sealed)`; `SimC`/`SimT`/`SimO` are used unparameterised,
  as in `JitEmitInv`'s own post-section references.
- Record projection application shape `fam_<X> E pt sealed A`.
- `proj1` / `proj2` nesting against the `C /\ T /\ O` association of each
  `sim_<X>_statement`.
