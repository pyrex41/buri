open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

val _=new_theory "ContractWorld";
(* Require agreement only on added slots. Old slots retain their bindings. *)
Definition compatibleB_def:
 compatibleB C (w:world) (t:world) (u:world) (v:world) ⇔
 u.supply = v.supply ∧ w.supply ≤ u.supply ∧ u.events = w.events ∧
 v.events = t.events ∧ u.globals = w.globals ∧ v.globals = t.globals ∧
 ∀i. (ALOOKUP u.heap i = ALOOKUP w.heap i ∧ ALOOKUP v.heap i = ALOOKUP t.heap i) ∨
 (ALOOKUP w.heap i = NONE ∧ ALOOKUP t.heap i = NONE ∧
  ∃arg a l b r. ALOOKUP u.heap i = SOME (arg,a,l) ∧
   ALOOKUP v.heap i = SOME (arg,b,r) ∧ opens C arg a l b r)
End
Theorem contract_world_monotone:
 worlds C w t ∧ compatibleB C w t u v ⇒ worlds C u v
Proof
 simp [compatibleB_def,worlds_def] >> rpt strip_tac >> gvs [] >>
 qpat_x_assum ‘∀i. _ ∨ (_ ∧ _ ∧ _)’ (qspec_then ‘i’ strip_assume_tac) >>
 metis_tac []
QED
Theorem extended_clients:
 closedB p q N ∧ N l a r b ∧ worlds (certB p q N) w t ∧
 compatibleB (certB p q N) w t u v ⇒
 ∀ks out. replay p (λk. evalK p k l a u) ks out ⇔ replay q (λk. evalK q k r b v) ks out
Proof metis_tac [contract_world_monotone,graph_observers]
QED
val _=export_theory();
