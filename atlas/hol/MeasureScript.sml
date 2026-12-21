open HolKernel Parse boolLib bossLib listTheory arithmeticTheory SpecializeTheory;
val _=new_theory "Measure";
(* A fault is a terminal answer, distinguished from returning a usable body. *)
Definition settled_def:
 settled (f:num -> answer) ⇔ ∃b r. SND r ≠ Timeout ∧ ∀n. b ≤ n ⇒ f n = r
End
Definition returns_def:
 returns (f:num -> answer) x ⇔ ∃b ev. ∀n. b ≤ n ⇒ f n = (ev,OK x)
End
Theorem shift:
 (∀n. f (SUC n) = g n) ⇒ settled g ⇒ settled f
Proof
 rw [settled_def] >> qexistsl_tac [‘SUC b’,‘r’] >> simp [] >> Cases >> simp []
QED
Theorem constant:
 SND a ≠ Timeout ⇒ settled (λn. a)
Proof rw [settled_def] >> metis_tac []
QED
Theorem stable_bind:
 settled f ⇒ (∀x. returns f x ⇒ settled (λn. k n x)) ⇒
 settled (λn. bind (f n) (k n))
Proof
 simp [settled_def,returns_def] >> strip_tac >> Cases_on ‘r’ >> Cases_on ‘r'’ >> fs []
 >- (strip_tac >> qexistsl_tac [‘b’,‘(q,Fault d)’] >> rw [] >> simp [bind_def]) >>
 disch_then (qspec_then ‘d’ mp_tac) >> impl_tac >- metis_tac [] >>
 strip_tac >> qexistsl_tac [‘b+b'’,‘(q ++ FST r,SND r)’] >> simp [] >>
 rpt strip_tac >> ‘b ≤ n ∧ b' ≤ n’ by decide_tac >> simp [bind_def]
QED
Theorem stable_branch:
 settled f ⇒ settled g ⇒ settled (λn. branch x (f n) (g n))
Proof rpt strip_tac >> Cases_on ‘x=Sym 1’ >> Cases_on ‘x=Sym 0’ >> simp [branch_def,ETA_AX] >> irule constant >> simp [fail_def]
QED
Theorem gets:
 returns (λn. a) x ⇔ ∃ev. a = (ev,OK x)
Proof simp [returns_def] >> metis_tac [LESS_EQ_REFL]
QED
Theorem projections:
 (returns (λn. headD a) x ⇒ ∃y. a = Cell x y) ∧
 (returns (λn. tailD a) x ⇒ ∃y. a = Cell y x)
Proof Cases_on ‘a’ >> simp [gets,headD_def,tailD_def,ret_def,fail_def]
QED
Theorem prim_done:
 SND (ret x) ≠ Timeout ∧ SND (headD x) ≠ Timeout ∧ SND (tailD x) ≠ Timeout ∧
 SND (equalD x y) ≠ Timeout ∧ SND (pairD x) ≠ Timeout ∧
 SND (numberD x) ≠ Timeout ∧ SND (addD x y) ≠ Timeout ∧
 SND (subD x y) ≠ Timeout ∧ SND (mulD x y) ≠ Timeout ∧ SND (lessD x y) ≠ Timeout
Proof
 Cases_on ‘x’ >> Cases_on ‘y’ >>
 simp [ret_def,fail_def,headD_def,tailD_def,equalD_def,pairD_def,numberD_def,
       addD_def,subD_def,mulD_def,lessD_def,checked_def] >> rw []
QED
Definition mass_def:
 (mass (Cell l r) = SUC (mass l + mass r)) ∧ (mass x = 0)
End
Definition down_def:
 down n x ⇔ ∀t a r. x = Cell t (Cell a r) ⇒ mass a < n ∧ (∀b w. r = Cell b w ⇒ mass b < n)
End
val _=export_theory();



