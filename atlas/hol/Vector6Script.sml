open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

val _=new_theory "Vector6";
Definition ans6_def:
 ans6 relW P (s,w:world) (u,t:world) ⇔ relW w t ∧
 (case (s,u) of (OK a,OK b) => P a b | (Fault a,Fault b) => a=b
 | (Timeout,Timeout) => T | _ => F)
End
Definition vec_def:
 vec C P n X Y ⇔ follows (ans6 (worlds C) P) (X n) Y ∧
   follows (λy x. ans6 (worlds C) P x y) (Y n) X
End
Theorem ans_flip:
 (λy x. ans6 relW P x y) = ans6 (λt w. relW w t) (λb a. P a b)
Proof
 simp [FUN_EQ_THM] >> qx_genl_tac [‘x’,‘y’] >> PairCases_on ‘x’ >> PairCases_on ‘y’ >>
 Cases_on ‘x0’ >> Cases_on ‘y0’ >> simp [ans6_def,EQ_SYM_EQ]
QED
Theorem vec_eq:
 vec C (=) = tracks C
Proof
 ‘ans6 (worlds C) (=) = agrees C’ by
 (simp [FUN_EQ_THM] >> qx_genl_tac [‘x’,‘y’] >> PairCases_on ‘x’ >> PairCases_on ‘y’ >>
 Cases_on ‘x0’ >> Cases_on ‘y0’ >> simp [ans6_def,agrees_def,CONJ_COMM]) >>
 simp [FUN_EQ_THM,vec_def,tracks_def]
QED
Theorem follow_vec:
 follows (ans6 relW P) x Y ∧
 (∀v u w t. relW w t ∧ P v u ⇒ follows (ans6 relW Q) (f v w) (λk. g k u t)) ⇒
 follows (ans6 relW Q) (nextK x f) (λk. nextK (Y k) (g k))
Proof
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [follows_def,nextK_def] >>
 rpt strip_tac >> Cases_on ‘y’ >> Cases_on ‘q’ >> gvs [ans6_def,nextK_def]
 >- (qexistsl_tac [‘(Fault d,r')’,‘m’] >> simp [nextK_def,ans6_def])
 >> first_x_assum (qspecl_then [‘d’,‘d'’,‘r’,‘r'’] mp_tac) >>
 simp [] >> strip_tac >> qexistsl_tac [‘y’,‘MAX m m'’] >>
 simp [nextK_def,MAX_LE]
QED
Theorem vec_bind:
 vec C P n X Y ∧
 (∀v u w t. worlds C w t ∧ P v u ⇒ vec C Q n (λk. f k v w) (λk. g k u t)) ⇒
 vec C Q n (λk. nextK (X k) (f k)) (λk. nextK (Y k) (g k))
Proof
 simp [vec_def,ans_flip] >> strip_tac >> conj_tac >>
 irule follow_vec >- (qexists_tac ‘P’ >> simp []) >> qexists_tac ‘λb a. P a b’ >> simp []
QED
Theorem vec_step:
 vec C P n (λk. X (SUC k)) (λk. Y (SUC k)) ⇒ vec C P (SUC n) X Y
Proof
 simp [vec_def,follows_def] >> rpt strip_tac >>
 res_tac >- (qexistsl_tac [‘y’,‘SUC m’] >> simp [] >> Cases >> simp []) >>
 qexistsl_tac [‘x'’,‘SUC m’] >> simp [] >> Cases >> simp []
QED
Theorem vec_delay:
 vec C P n X Y ∧ vec C P (SUC n) X Y ∧ (∀k. Z (SUC k) = pad5 m w X k) ⇒
 vec C P (SUC n) Z Y
Proof
 simp [vec_def,follows_def,pad5_def] >> rpt strip_tac >- (Cases_on ‘m ≤ n’ >> gvs [] >> metis_tac []) >> res_tac >>
 qexistsl_tac [‘x’,‘SUC (MAX m m')’] >> simp [] >> Cases >> simp [MAX_LE]
QED
val _=export_theory();




