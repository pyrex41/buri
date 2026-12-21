open HolKernel Parse boolLib bossLib listTheory pred_setTheory arithmeticTheory;
val _=new_theory "Agenda";
(* A finite branching tree up to D, followed only by canonical keys.
   A work item is a key and its reverse path. *)
Definition children_def:
 children next k h = MAP (λx. (x,k::h)) (next k h)
End
Definition tree_def:
 (tree next 0 k h = {(k,h)}) ∧
 (tree next (SUC n) k h =
   (k,h) INSERT BIGUNION (IMAGE (λx. tree next n x (k::h)) (set (next k h))))
End
Theorem tree_finite:
 ∀n k h. FINITE (tree next n k h)
Proof Induct >> simp [tree_def,FINITE_BIGUNION,PULL_EXISTS]
QED
Theorem root:
 ∀n k h. (k,h) ∈ tree next n k h
Proof Cases >> simp [tree_def]
QED
Theorem inside:
 ∀n r l k h x. (k,h) ∈ tree next n r l ∧ MEM x (next k h) ∧
 LENGTH h < n + LENGTH l ⇒ (x,k::h) ∈ tree next n r l
Proof
 Induct >> simp [tree_def,PULL_EXISTS] >> rw [] >>
 disj2_tac
 >- (qexists_tac ‘x’ >> simp [root]) >>
 qexists_tac ‘x'’ >> simp [] >> first_x_assum irule >> simp [ADD_CLAUSES]
QED
Inductive visit:
[~stop:] visit next [] ds ds
[~skip:] MEM k (MAP FST ds) ∧ visit next todo ds out ⇒ visit next ((k,h)::todo) ds out
[~expand:] ¬MEM k (MAP FST ds) ∧
  visit next (children next k h ++ todo) ((k,h)::ds) out ⇒
  visit next ((k,h)::todo) ds out
End
Definition closed_def:
 closed next allowed ⇔ ∀k h x. (k,h) ∈ allowed ∧ MEM x (next k h) ⇒ (x,k::h) ∈ allowed
End
Theorem finite_agenda:
 FINITE pool ∧ closed next allowed ∧ IMAGE FST allowed ⊆ pool ⇒
 ∀n todo ds. CARD (pool DIFF set (MAP FST ds)) = n ∧ set todo ⊆ allowed ⇒
 ∃out. visit next todo ds out
Proof
 strip_tac >> ho_match_mp_tac COMPLETE_INDUCTION >>
 gen_tac >> strip_tac >> Induct_on ‘todo’ >- metis_tac [visit_stop] >>
 gen_tac >> PairCases_on ‘h’ >> PURE_REWRITE_TAC [LIST_TO_SET,INSERT_SUBSET] >> rpt strip_tac >>
 Cases_on ‘MEM h0 (MAP FST ds)’
 >- metis_tac [visit_skip] >>
 ‘h0 ∈ pool’ by (qpat_x_assum ‘IMAGE _ _ ⊆ _’ (mp_tac o REWRITE_RULE [SUBSET_DEF]) >> disch_then irule >> simp [IN_IMAGE] >>
   qexists_tac ‘(h0,h1)’ >> simp []) >>
 ‘set (children next h0 h1 ++ todo) ⊆ allowed’
 by (fs [closed_def,children_def,SUBSET_DEF,MEM_MAP] >> rw [] >> metis_tac []) >>
 ‘CARD (pool DIFF set (MAP FST ((h0,h1)::ds))) < n’
 by (qpat_x_assum ‘CARD _ = n’ (fn th => PURE_REWRITE_TAC [SYM th]) >> irule CARD_PSUBSET >> simp [PSUBSET_DEF] >> conj_tac >- simp [SUBSET_DEF] >> simp [EXTENSION] >> qexists_tac ‘h0’ >> simp []) >>
 metis_tac [visit_expand]
QED
Theorem begin_visit:
 FINITE pool ∧ closed next a ∧ IMAGE FST a ⊆ pool ∧ (r,[]) ∈ a ⇒ ∃out. visit next [(r,[])] [] out
Proof strip_tac >> mp_tac (Q.INST [‘pool’ |-> ‘pool’,‘allowed’ |-> ‘a’,‘next’ |-> ‘next’] finite_agenda) >> impl_tac >- simp [] >> disch_then (qspecl_then [‘CARD pool’,‘[(r,[])]’,‘[]’] mp_tac) >> simp [INSERT_SUBSET]
QED
Theorem termination:
 FINITE generic ∧ (∀k h x. D ≤ LENGTH h ∧ MEM x (next k h) ⇒ x ∈ generic) ⇒
 ∃out. visit next [(r,[])] [] out
Proof
 strip_tac >>
 qabbrev_tac ‘a = tree next D r [] ∪ {z | D ≤ LENGTH (SND z) ∧ FST z ∈ generic}’ >>
 qabbrev_tac ‘pool = IMAGE FST (tree next D r []) ∪ generic’ >>
 irule begin_visit >> qexistsl_tac [‘a’,‘pool’] >>
 simp [Abbr ‘a’,Abbr ‘pool’,tree_finite,root,closed_def,INSERT_SUBSET,SUBSET_DEF,PULL_EXISTS] >>
  conj_tac >- metis_tac [] >> (rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> Cases_on ‘D ≤ LENGTH h’
    >- (disj2_tac >> simp [] >> metis_tac []) >>
    disj1_tac >> irule inside >> fs [] >> metis_tac [NOT_LE])
QED
Theorem child_keys[simp]:
 MAP FST (children next k h) = next k h
Proof simp [children_def,MAP_MAP_o,combinTheory.o_DEF,MAP_ID]
QED
Theorem visit_closed:
 ∀todo ds out. visit next todo ds out ⇒
  set (MAP FST ds) ⊆ set (MAP FST out) ∧
  set (MAP FST todo) ⊆ set (MAP FST out) ∧
 (ALL_DISTINCT (MAP FST ds) ⇒ ALL_DISTINCT (MAP FST out)) ∧
 (∀k h. MEM(k,h) out ∧ ¬MEM(k,h) ds ⇒ set (next k h) ⊆ set (MAP FST out))
Proof
 ho_match_mp_tac visit_ind >> simp [SUBSET_DEF] >> rw [] >> metis_tac []
QED
val _=export_theory();





