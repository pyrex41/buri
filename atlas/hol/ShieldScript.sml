open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open AutoEscapeTheory FlexRowsTheory EscapingTheory DialogTheory;
val _=new_theory "Shield";
Inductive edit:
[~var:] edit (Var x) (Var x)
[~lit:] edit (Lit z) (Lit z)
[~quote:] edit (Quoted z) (Quoted z)
[~pair:] edit a b ∧ edit c d ⇒ edit (More a c) (More b d)
[~seq:] edit a b ∧ edit c d ⇒ edit (SeqK a c) (SeqK b d)
[~invoke:] edit a b ∧ edit c d ⇒ edit (Invoke a c) (Invoke b d)
[~prim:] edit a b ⇒ edit (Prim k a) (Prim k b)
[~branch:] edit g h ∧ edit a b ∧ edit c d ⇒ edit (IfK g a c) (IfK h b d)
[~yes:] edit a b ⇒ edit (IfK (Quoted (Sym 1)) a dead) b
[~no:] edit a b ⇒ edit (IfK (Quoted (Sym 0)) dead a) b
[~lambda:] edit a b ∧
 (used (Lam i arg b) = [] ⇒ used (Lam i arg a) = []) ⇒
 edit (Lam i arg a) (Lam i arg b)
End
Theorem subset_use:
 ∀a b. edit a b ⇒ ∀v. MEM v (used b) ⇒ MEM v (used a)
Proof
 ho_match_mp_tac edit_ind >> simp [used_def,MEM_FILTER] >> metis_tac []
QED
Definition agree_def:
 agree l b r ⇔ ∀v. MEM v (used b) ⇒ ∃z. ALOOKUP l v = SOME z ∧ ALOOKUP r v = SOME z
End
Theorem cap_agree:
 edit a b ∧ agree l (Lam i arg b) r ⇒
 agree (captures arg a l) (Lam i arg b) (captures arg b r)
Proof
 simp [agree_def,used_def,MEM_FILTER] >> metis_tac [filtered_slot,subset_use]
QED
Theorem cap_same:
 edit a b ∧ (used (Lam i arg b) = [] ⇒ used (Lam i arg a) = []) ∧
 agree l (Lam i arg b) r ⇒
 (captures arg a l = [] ⇔ captures arg b r = [])
Proof
 strip_tac >> Cases_on ‘used (Lam i arg b) = []’
 >- (fs [captures_def,used_def] >> simp []) >>
 drule_all cap_agree >> simp [agree_def] >> strip_tac >>
 ‘∃x. MEM x (used (Lam i arg b))’ by
 (Cases_on ‘used (Lam i arg b)’ >> gvs [] >> metis_tac [MEM]) >>
 res_tac >> Cases_on ‘captures arg a l = []’ >> Cases_on ‘captures arg b r = []’ >> gvs []
QED
Theorem extend:
 agree l (Lam i (SOME x) b) r ⇒ agree ((x,v)::l) b ((x,v)::r)
Proof simp [agree_def,used_def,MEM_FILTER,ALOOKUP_def] >> rw [] >> metis_tac []
QED
Theorem edit_flex:
 ∀a b. edit a b ⇒ ∀l r. agree l b r ⇒ flex p q N l a r b
Proof
 ho_match_mp_tac edit_strongind >> rpt conj_tac >> rpt strip_tac
 >- (irule flex_value >> fs [agree_def,used_def,leaf_def] >> metis_tac [])
 >- (irule flex_value >> simp [leaf_def])
 >- (irule flex_value >> simp [leaf_def])
 >- (irule flex_pair >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_seq >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_invoke >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_prim >> fs [agree_def,used_def])
 >- (irule flex_branch >> fs [agree_def,used_def] >> metis_tac [])
 >- (irule flex_yes >> simp [leaf_def])
 >- (irule flex_no >> simp [leaf_def])
 >> Cases_on ‘arg’
 >- (irule flex_thunk >> conj_tac >- metis_tac [cap_same] >>
     drule_all cap_agree >> simp [agree_def,used_def,MEM_FILTER])
 >> irule flex_lambda >> metis_tac [cap_same,extend,cap_agree]
QED
val _=export_theory();

