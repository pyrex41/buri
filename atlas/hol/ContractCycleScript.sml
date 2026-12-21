open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

val _=new_theory "ContractCycle";
Definition sendB_def:
 sendB a d = More (Prim ConsK (More a (More (Lit d) (Lit Nil)))) (Lit Nil)
End
Definition rowB_def:
 rowB a i d = IfK (Prim TlK (More (Var 57) (Lit Nil))) a
  (SeqK (eff6 a) (Named i (sendB a d)))
End
Definition tableB_def:
 tableB a d : functions = [(0,[57],rowB a 1 (Sym 0)); (1,[57],rowB a 0 d)]
End
Definition cycleB_def:
 cycleB s d (l:envK) a r b ⇔ ∃x. l = [(57,Cell s x)] ∧ r = l ∧
 ((a = rowB pickBody 1 (Sym 0) ∧ b = rowB (Lit s) 1 (Sym 0)) ∨
  (a = rowB pickBody 0 d ∧ b = rowB (Lit s) 0 d))
End
Definition spineB_def:
 spineB s d = BuildC F (BuildC T (leafProof s) (WeakenC (GiveC d))) (GiveC Nil)
End
Theorem send_proved:
 checkC [(57,pairClaim s)] (sendB pickBody d)
  (PairV (pairClaim s) (ExactV Nil)) (spineB s d)
Proof
 simp [checkC_def,spineB_def,pairClaim_def,leafProof_def,sendB_def,pickBody_def,
       codeC_def,validC_def,resultC_def,ALOOKUP_def]
QED
Theorem headB:
 certB p q N [(57,Cell s x)] pickBody [(57,Cell s x)] (Lit s)
Proof metis_tac [legacy_certificate_embedding,thorn_intro,calleeS]
QED
Theorem row_stepB:
 ALOOKUP (p:functions) i = SOME ([57],a) ∧ ALOOKUP q i = SOME ([57],b) ∧
 (∀y. N [(57,Cell s y)] a [(57,Cell s y)] b) ⇒
 certB p q N [(57,Cell s x)] (rowB pickBody i d)
             [(57,Cell s x)] (rowB (Lit s) i d)
Proof
 strip_tac >> simp [rowB_def] >> irule certB_branch >>
 REPEAT (FIRST [irule certB_seq,irule headB,irule certB_prim,irule certB_pair,conj_tac,
  (irule certB_value >> simp [leaf_def] >> NO_TAC)]) >>
 TRY (simp [eff6_def] >> irule certB_prim >> irule certB_pair >> simp [headB] >>
  irule certB_value >> simp [leaf_def] >> NO_TAC) >>
 irule certB_contract >> reverse conj_tac
 >- (simp [sendB_def] >> REPEAT (FIRST [irule headB,irule certB_prim,irule certB_pair,
      conj_tac,irule certB_value]) >> simp [leaf_def]) >>
 qexistsl_tac [‘a’,‘b’,‘[(57,pairClaim s)]’,‘PairV (pairClaim s) (ExactV Nil)’,
               ‘spineB s d’,‘[57]’,‘[57]’] >>
 simp [send_proved] >> simp [pairClaim_def,satC_def,contextC_def,ALOOKUP_def] >>
 rpt strip_tac >> BasicProvers.every_case_tac >> gvs [argsK_def,satC_def]
QED
Theorem cycle_closed:
 closedB (tableB pickBody d) (tableB (Lit s) d) (cycleB s d)
Proof
 simp [closedB_def] >> rpt gen_tac >> simp [Once cycleB_def] >> rpt strip_tac >> gvs [] >>
 irule row_stepB >> simp [tableB_def,ALOOKUP_def,cycleB_def]
QED
Theorem mutual_clients:
 ∀ks out.
 replay (tableB pickBody d)
   (λk. evalK (tableB pickBody d) k [(57,Cell s x)] (rowB pickBody 1 (Sym 0)) initial) ks out ⇔
 replay (tableB (Lit s) d)
   (λk. evalK (tableB (Lit s) d) k [(57,Cell s x)] (rowB (Lit s) 1 (Sym 0)) initial) ks out
Proof
 match_mp_tac (GEN_ALL graph_observers) >> qexists_tac ‘cycleB s d’ >>
 simp [cycle_closed,initial_related,cycleB_def]
QED
Theorem cycle_result:
 observeK (evalK (tableB pickBody (Sym 1)) 24 [(57,Cell s (Sym 0))]
   (rowB pickBody 1 (Sym 0)) initial) = ([s;s],OK s)
Proof EVAL_TAC
QED

Theorem two_effects:
 replay (tableB (Lit s) (Sym 1))
  (λk. evalK (tableB (Lit s) (Sym 1)) k [(57,Cell s (Sym 0))]
    (rowB (Lit s) 1 (Sym 0)) initial) [] [([s;s],OK s)]
Proof
 PURE_ONCE_REWRITE_TAC [GSYM mutual_clients] >>
 simp [replay_def,dialogue_def] >> qexists_tac ‘24’ >> EVAL_TAC
QED
val _=export_theory();
