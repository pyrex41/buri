open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;

val _=new_theory "ContractCapture";
Definition quietC_def:
 (quietC (UseC i p) ⇔ T) ∧ (quietC (GiveC x) ⇔ T) ∧
 (quietC (BuildC f a b) ⇔ quietC a ∧ quietC b) ∧
 (quietC (ProjectC side p q a) ⇔ quietC a) ∧
 (quietC (WeakenC a) ⇔ quietC a) ∧ (quietC (EventC a) ⇔ F)
End
Theorem make_pairC:
 pure5 l a x ∧ pure5 l b y ⇒
 pure5 l (if flag then Prim ConsK (More a (More b (Lit Nil))) else More a b) (Cell x y)
Proof
 Cases_on ‘flag’ >> simp [] >> strip_tac
 >- (irule pure5_prim >> qexists_tac ‘Cell x (Cell y Nil)’ >>
     simp [argsK_def,stepK_def] >> irule pure5_pair >> simp [] >>
     irule pure5_pair >> simp [] >> irule pure5_leaf >> simp [leaf_def])
 >> metis_tac [pure5_pair]
QED
Theorem make_selectC:
 pure5 l a (Cell x y) ⇒ pure5 l (Prim (if side then HdK else TlK) (More a (Lit Nil)))
  (if side then x else y)
Proof
 strip_tac >> irule pure5_prim >> qexists_tac ‘Cell (Cell x y) Nil’ >>
 Cases_on ‘side’ >> simp [argsK_def,stepK_def,liftK_def,headD_def,tailD_def,ret_def] >>
 irule pure5_pair >> simp [] >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem purityC:
 ∀pf. quietC pf ∧ validC ctx pf ∧ contextC ctx l ⇒
 ∃x. pure5 l (codeC pf) x ∧ satC (resultC pf) x
Proof
 Induct >> simp [quietC_def,validC_def,codeC_def,resultC_def,satC_def] >> rpt strip_tac
 >- (fs [contextC_def] >> res_tac >> qexists_tac ‘x’ >> simp [] >>
     irule pure5_leaf >> simp [leaf_def])
 >- (irule pure5_leaf >> simp [leaf_def])
 >- metis_tac [make_pairC]
 >- (res_tac >> gvs [satC_def] >> Cases_on ‘b’ >> metis_tac [make_selectC])
 >> metis_tac []
QED
Datatype:
 stackC = ReturnC | CaptureC num num num stackC
End
Definition srcC_def:
 (srcC ReturnC a = a) ∧
 (srcC (CaptureC i x slot more) a = Lam i (SOME x) (srcC more a))
End
Definition dstC_def:
 (dstC ReturnC b = b) ∧
 (dstC (CaptureC i x slot more) b =
    Local slot (Lit (Num 0)) (Lam i (SOME x) (SeqK (Var slot) (dstC more b))))
End
Definition legalC_def:
 (legalC ctx ReturnC ⇔ T) ∧
 (legalC ctx (CaptureC i x slot more) ⇔ x ≠ slot ∧ ALOOKUP ctx x = NONE ∧ legalC ctx more)
End
Definition coveredC_def:
 coveredC ctx a ⇔ ∀x c. ALOOKUP ctx x = SOME c ⇒ MEM x (used a)
End
Theorem coverageC:
 ∀stack. legalC ctx stack ∧ coveredC ctx a ⇒ coveredC ctx (srcC stack a)
Proof
 Induct >> simp [legalC_def,coveredC_def,srcC_def,used_def,MEM_FILTER] >>
 rpt strip_tac >> fs [coveredC_def] >> metis_tac [optionTheory.NOT_SOME_NONE]
QED
Theorem keepC:
 coveredC ctx a ∧ contextC ctx l ∧ ALOOKUP ctx x = NONE ⇒
 contextC ctx ((x,v)::captures (SOME x) a l)
Proof
 rw [coveredC_def,contextC_def,ALOOKUP_def] >> gvs [] >>
 metis_tac [filtered_slot,optionTheory.SOME_11,optionTheory.NOT_SOME_NONE]
QED
Theorem nonemptyC:
 coveredC ctx a ∧ contextC ctx l ∧ ALOOKUP ctx x = NONE ∧ ctx ≠ [] ⇒
 captures (SOME x) a l ≠ []
Proof
 strip_tac >> Cases_on ‘ctx’ >> gvs [] >> PairCases_on ‘h’ >>
 CCONTR_TAC >> ‘contextC ((h0,h1)::t) ((x,Nil)::captures (SOME x) a l)’ by metis_tac [keepC] >>
 pop_assum mp_tac >> gvs [contextC_def,ALOOKUP_def] >> qexistsl_tac [‘h0’,‘h1’] >> simp []
QED
Definition sealC_def:
 sealC ctx stack a v pf ⇔ ctx ≠ [] ∧ legalC ctx stack ∧ coveredC ctx a ∧
  checkC ctx a (ExactV v) pf ∧ quietC pf
End
Theorem captureC:
 ∀stack l r. sealC ctx stack a v pf ∧ contextC ctx l ⇒
 cert6 p q N l (srcC stack a) r (dstC stack (Lit v))
Proof
 Induct >> simp [sealC_def,legalC_def,srcC_def,dstC_def] >> rpt strip_tac
 >- (irule cert6_computed >> qexists_tac ‘v’ >> reverse conj_tac
     >- (irule pure5_leaf >> simp [leaf_def]) >>
     fs [checkC_def] >> drule_all purityC >> strip_tac >> gvs [satC_def]) >>
 irule cert6_slot >> irule cert6_lambda >> reverse conj_tac
 >- (‘coveredC ctx (srcC stack a)’ by metis_tac [coverageC] >>
     ‘captures (SOME n0) (srcC stack a) l ≠ []’ by metis_tac [nonemptyC] >>
     simp [] >> simp [captures_def,used_def,MEM_FILTER]) >>
 gen_tac >> irule cert6_read >> first_x_assum irule >>
 fs [sealC_def] >> metis_tac [keepC,coverageC]
QED
val _=export_theory();

