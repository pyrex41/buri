open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;

open ContractTheory;
val _=new_theory "ContractCall";
Definition guardC_def:
 guardC pat x y ⇔ x = y ∧ satC pat x
End
Theorem strengthenC:
 agrees C x y ∧ (∀v t. x = (OK v,t) ⇒ satC pat v) ⇒
 ans6 (worlds C) (guardC pat) x y
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> Cases_on ‘q’ >> simp [agrees_def] >>
 rpt strip_tac >> gvs [ans6_def,guardC_def]
QED
Theorem liftC:
 tracks C n X Y ∧ (∀k v t. X k = (OK v,t) ⇒ satC pat v) ⇒
 vec C (guardC pat) n X Y
Proof
 simp [vec_def,tracks_def,follows_def] >> rpt strip_tac >> res_tac
 >- (qexistsl_tac [‘y’,‘m’] >> metis_tac [strengthenC]) >>
 qexistsl_tac [‘x’,‘m’] >> simp [] >> irule strengthenC >>
 metis_tac [LESS_EQ_REFL]
QED
Theorem checked_vector:
 timed C p q n l a r b ∧ checkC ctx a pat pf ∧ contextC ctx l ∧ worlds C w t ⇒
 vec C (guardC pat) n (λk. evalK p k l a w) (λk. evalK q k r b t)
Proof
 rw [timed_def] >> irule liftC >> simp [] >> metis_tac [checker_sound]
QED
Theorem callC:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧ LENGTH xs = LENGTH ys ∧
 timed C p q n l args r rest ∧ checkC ctx args pat pf ∧ contextC ctx l ∧
 (∀v. satC pat v ∧ LENGTH xs = LENGTH (argsK v) ⇒
      timed C p q n (ZIP (xs,argsK v)) a (ZIP (ys,argsK v)) b) ⇒
 timed C p q (SUC n) l (Named i args) r (Named j rest)
Proof
 strip_tac >> simp [timed_def] >> rpt strip_tac >>
 irule tracks_step >> simp [evalK_def] >> PURE_ONCE_REWRITE_TAC [GSYM vec_eq] >>
 ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘guardC pat’ >> conj_tac
 >- (irule checked_vector >> metis_tac []) >>
 simp [guardC_def,vec_eq] >> rpt strip_tac >>
 Cases_on ‘LENGTH ys = LENGTH (argsK xs')’ >> gvs [] >>
 TRY (irule tracks_const >> simp [bad_def,agrees_def] >> NO_TAC) >>
 metis_tac [timed_def]
QED
Definition passC_def:
 passC p q N l i args r j rest ctx pat pf ⇔
 ∃xs a ys b. ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 LENGTH xs = LENGTH ys ∧ checkC ctx args pat pf ∧ contextC ctx l ∧
 cert6 p q N l args r rest ∧
 ∀v. satC pat v ∧ LENGTH xs = LENGTH (argsK v) ⇒
 cert6 p q N (ZIP (xs,argsK v)) a (ZIP (ys,argsK v)) b
End
Theorem call_clients:
 closed6 p q N ∧ passC p q N l i args r j rest ctx pat pf ⇒
 ∀ks out. replay p (λk. evalK p k l (Named i args) initial) ks out ⇔
           replay q (λk. evalK q k r (Named j rest) initial) ks out
Proof
 rw [passC_def,replay_def] >>
 ‘∀n. timed (cert6 p q N) p q n l (Named i args) r (Named j rest)’ by
 (Cases >- simp [idle] >> irule callC >> reverse conj_tac >- metis_tac [guarded6] >>
  qexistsl_tac [‘a’,‘b’,‘ctx’,‘pat’,‘pf’,‘xs’,‘ys’] >> simp [] >> metis_tac [guarded6]) >>
 ho_match_mp_tac (GEN_ALL replay_step) >> qexists_tac ‘cert6 p q N’ >>
 metis_tac [guarded6,timed_def,initial_related,dialogue_sound]
QED
val _=export_theory();


