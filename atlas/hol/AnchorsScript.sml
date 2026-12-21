open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory;
val _=new_theory "Anchors";
Inductive higher:
[~var:] MEM x vs ⇒ higher vs (Var x)
[~quote:] higher vs (Quoted z)
[~seq:] higher vs a ∧ higher vs b ⇒ higher vs (SeqK a b)
[~invoke:] higher vs a ∧ higher vs b ⇒ higher vs (Invoke a (More b (Lit Nil)))
[~effect:] higher vs a ⇒ higher vs (Prim PerformK (More a (Lit Nil)))
[~yes:] higher vs a ∧ higher vs b ⇒ higher vs (IfK (Quoted (Sym 1)) a b)
[~no:] higher vs a ∧ higher vs b ⇒ higher vs (IfK (Quoted (Sym 0)) a b)
[~branch:] MEM x vs ∧ higher vs a ∧ higher vs b ⇒ higher vs (IfK (Var x) a b)
[~lambda:] higher (x::vs) a ⇒ higher vs (Lam i (SOME x) a)
End
Definition anchor_def:
 (anchor [] a = a) ∧ (anchor (x::xs) a = SeqK (Var x) a)
End
Definition shield_def:
 (shield opt (Lam i arg a) = Lam i arg (anchor (used (Lam i arg a)) (shield opt a))) ∧
 (shield opt (More a b) = More (shield opt a) (shield opt b)) ∧
 (shield opt (Prim k a) = Prim k (shield opt a)) ∧
 (shield opt (SeqK a b) = SeqK (shield opt a) (shield opt b)) ∧
 (shield opt (Invoke a b) = Invoke (shield opt a) (shield opt b)) ∧
 (shield opt (IfK g a b) =
  if opt ∧ g = Quoted (Sym 1) then shield opt a else
  if opt ∧ g = Quoted (Sym 0) then shield opt b else
  IfK g (shield opt a) (shield opt b)) ∧
 (shield opt e = e)
End
Theorem scope_higher:
 ∀vs a. higher vs a ⇒ ∀x. MEM x (used a) ⇒ MEM x vs
Proof ho_match_mp_tac higher_ind >> simp [used_def,MEM_FILTER] >> metis_tac []
QED
Theorem uses_anchor:
 ∀xs a v. MEM v (used (anchor xs a)) ⇒ MEM v xs ∨ MEM v (used a)
Proof Cases >> simp [anchor_def,used_def] >> metis_tac []
QED
Theorem no_new:
 ∀e v. MEM v (used (shield opt e)) ⇒ MEM v (used e)
Proof
 Induct >> simp [shield_def,used_def,MEM_FILTER] >> rw [] >> fs [used_def] >>
 metis_tac [uses_anchor,MEM_FILTER]
QED
Theorem guarded_lam:
 edit (shield F a) (shield T a) ⇒ edit (shield F (Lam i arg a)) (shield T (Lam i arg a))
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [shield_def] >> irule edit_lambda >>
 Cases_on ‘used (Lam i arg a)’ >> simp [anchor_def,edit_seq,edit_var]
 >- (gvs [used_def] >> Cases_on ‘FILTER (λy. SOME y ≠ arg) (used (shield F a))’ >>
     fs [] >> metis_tac [no_new,MEM_FILTER,MEM])
 >> ‘MEM h (used (Lam i arg a))’ by simp [] >> fs [used_def,MEM_FILTER] >>
 simp [used_def]
QED
Theorem by_construction:
 ∀vs a. higher vs a ⇒ edit (shield F a) (shield T a)
Proof
 ho_match_mp_tac higher_ind >> rpt conj_tac >> rpt strip_tac >>
 TRY (irule guarded_lam >> simp [] >> NO_TAC) >>
 simp [shield_def,edit_yes,edit_no,edit_branch,edit_var,edit_quote,edit_seq,
       edit_prim,edit_invoke,edit_pair,edit_lit]
QED
Theorem shield_higher:
 ∀vs a. higher vs a ⇒ higher vs (shield opt a)
Proof
 ho_match_mp_tac higher_strongind >> simp [shield_def,higher_var,higher_quote,higher_invoke,
  higher_seq,higher_effect,higher_branch] >> rpt strip_tac
 >> TRY (rw [] >> simp [higher_yes,higher_no] >> NO_TAC)
 >> irule higher_lambda >> Cases_on ‘used (Lam i (SOME x) a)’ >> simp [anchor_def] >>
 irule higher_seq >> simp [] >> irule higher_var >>
 ‘MEM h (used (Lam i (SOME x) a))’ by simp [] >>
 metis_tac [scope_higher,higher_lambda,MEM]
QED
val _=export_theory();
