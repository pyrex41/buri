open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

val _=new_theory "Ordered";
Definition spineA_def:
 (spineA [] = Lit Nil) ∧ (spineA (a::xs) = More a (spineA xs))
End
Definition specPrune_def:
 specPrune key (args:(expr # expr) list) = spineA (prune key (MAP SND args))
End
Definition columnA_def:
 columnA (p,q,N) (l,r) k (a,b) ⇔
 if staticD k then ∃v. k = quoteD v ∧ pure5 l a v else certB p q N l a r b
End
Definition specPrunable_def:
 specPrunable (p,q,N) key args (l,r) ⇔ closedB p q N ∧
 LIST_REL (columnA (p,q,N) (l,r)) key args
End
Definition specSameOrderedRun_def:
 specSameOrderedRun (p,q,N) (l,r) args rest key ⇔
 ∀w t n. worlds (certB p q N) w t ⇒ vec (certB p q N) (values6 key) n
   (λk. evalK p k l (spineA (MAP FST args)) w) (λk. evalK q k r rest t)
End
Theorem columns_plan:
 ∀key args. LIST_REL (columnA (p,q,N) (l,r)) key args ⇒
 ∃obs. plan6 l key (spineA (MAP FST args)) (specPrune key args) obs ∧
 (∀a b. MEM (a,b) obs ⇒ certB p q N l a r b)
Proof
 simp [specPrune_def] >> Induct >> Cases_on ‘args’ >> simp [spineA_def,prune_def] >>
 TRY (qexists_tac ‘[]’ >> simp [plan6_end6] >> NO_TAC) >>
 PairCases_on ‘h’ >> simp [columnA_def] >> gen_tac >> strip_tac >> res_tac >>
 Cases_on ‘staticD h'’ >> gvs [spineA_def]
 >- (qexists_tac ‘obs’ >> metis_tac [plan6_omit]) >>
 qexists_tac ‘(h0,h1)::obs’ >> simp [plan6_keep] >> metis_tac []
QED
Theorem pruning_preserves_observations:
 ∀p key args env. specPrunable p key args env ⇒ specSameOrderedRun p env args (specPrune key args) key
Proof
 gen_tac >> PairCases_on ‘p’ >> rpt gen_tac >> PairCases_on ‘env’ >>
 simp [specPrunable_def,specSameOrderedRun_def] >> strip_tac >>
 drule columns_plan >> strip_tac >> rpt strip_tac >>
 drule prune_run6 >> metis_tac [guardedB]
QED
val _=export_theory();

