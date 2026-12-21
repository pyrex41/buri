open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory HeapTheory;
val _ = new_theory "WorldBijection";
Type links = “:num -> num -> bool”
Definition bij_def:
 bij (R:links) ⇔ ∀i j k h. R i j ∧ R k h ⇒ (i = k ⇔ j = h)
End
Definition grows_def:
 grows (R:links) R2 ⇔ ∀i j. R i j ⇒ R2 i j
End
Definition join_def:
 join (R:links) i j k h ⇔ R k h ∨ k = i ∧ h = j
End
Definition compatible_def:
 compatible (R:links) i j ⇔ ∀k h. R k h ⇒ (i = k ⇔ j = h)
End
Theorem join_bij:
 bij R ⇒ (bij (join R i j) ⇔ compatible R i j)
Proof simp [bij_def,compatible_def,join_def] >> metis_tac []
QED
Theorem join_extends:
 grows R (join R i j) ∧ join R i j i j
Proof simp [grows_def,join_def]
QED
Inductive related:
[~nil:] related R Nil Nil
[~sym:] related R (Sym k) (Sym k)
[~num:] related R (Num v) (Num v)
[~proc:] R i j ⇒ related R (Proc i) (Proc j)
[~pair:] related R a b ∧ related R c d ⇒ related R (Cell a c) (Cell b d)
End
Theorem related_grows:
 ∀x y. related R x y ⇒ grows R R2 ⇒ related R2 x y
Proof
 ho_match_mp_tac (Q.SPEC ‘R’ related_ind) >> simp [related_rules,grows_def] >>
 metis_tac [related_rules]
QED
Theorem preserves_alias:
 ∀x y. related R x y ⇒ bij R ⇒ ∀a b. related R a b ⇒ (x = a ⇔ y = b)
Proof
 ho_match_mp_tac (Q.SPEC ‘R’ related_ind) >> rpt conj_tac >> rpt (gen_tac ORELSE disch_tac) >> pop_assum mp_tac >>
 PURE_ONCE_REWRITE_TAC [related_cases] >> rpt strip_tac >> gvs [] >>
 metis_tac [bij_def]
QED
Theorem equality_instruction:
 bij R ∧ related R a b ∧ related R c d ⇒
 FST (stepK EqK [a;c] w) = FST (stepK EqK [b;d] t)
Proof
 simp [stepK_def,liftK_def,equalD_def,ret_def] >> strip_tac >> ‘a=c ⇔ b=d’ by metis_tac [preserves_alias] >> simp []
QED
Definition paired_def:
 paired C R w t ⇔ bij R ∧ LIST_REL (related R) w.events t.events ∧
  LIST_REL (λp q. FST p = FST q ∧ related R (SND p) (SND q)) w.globals t.globals ∧
  ∀i j. R i j ⇒ ∃x y. ALOOKUP w.heap i = SOME x ∧ ALOOKUP t.heap j = SOME y ∧ C R x y
End
Definition persistent_def:
 persistent C ⇔ ∀(R:links) R2 x y. grows R R2 ∧ C R x y ⇒ C R2 x y
End
Theorem empty_world:
 paired C (λi j. F) initial initial
Proof simp [paired_def,bij_def,initial_def]
QED
Theorem install:
 paired C R w t ∧ persistent C ∧ compatible R i j ∧ C (join R i j) x y ⇒
 paired C (join R i j)
    (w with <|supply := u; heap := (i,x)::w.heap|>)
    (t with <|supply := v; heap := (j,y)::t.heap|>)
Proof
 strip_tac >>
 ‘∀x y. C R x y ⇒ C (join R i j) x y’ by metis_tac [persistent_def,join_extends] >>
 ‘∀x y. related R x y ⇒ related (join R i j) x y’ by metis_tac [related_grows,join_extends] >>
 fs [paired_def] >> rpt strip_tac
 >- metis_tac [join_bij]
 >- (irule LIST_REL_mono >> qexists_tac ‘related R’ >> simp [])
 >- (irule LIST_REL_mono >> qexists_tac ‘λp q. FST p = FST q ∧ related R (SND p) (SND q)’ >> simp [])
 >> fs [join_def,compatible_def,ALOOKUP_def] >> gvs [] >>
 rpt IF_CASES_TAC >> gvs [] >> metis_tac []
QED
Theorem fresh_compatible:
 paired C R w t ∧ ALOOKUP w.heap i = NONE ∧ ALOOKUP t.heap j = NONE ⇒ compatible R i j
Proof simp [paired_def,compatible_def] >> metis_tac [optionTheory.NOT_NONE_SOME]
QED
Theorem reuse_compatible:
 bij R ∧ R i j ⇒ compatible R i j
Proof metis_tac [bij_def,compatible_def]
QED
Definition address_def:
 address i a b l w = if captures a b l = [] then 2*i else 2*w.supply+1
End
Theorem allocate_pair:
 paired C R w t ∧ persistent C ∧
 i = address s a b l w ∧ j = address z d e r t ∧ compatible R i j ∧
 C (join R i j) (a,b,captures a b l) (d,e,captures d e r) ⇒
 FST (closeK s a b l w) = OK (Proc i) ∧ FST (closeK z d e r t) = OK (Proc j) ∧
 related (join R i j) (Proc i) (Proc j) ∧
 paired C (join R i j) (SND (closeK s a b l w)) (SND (closeK z d e r t))
Proof
 strip_tac >> gvs [address_def,closeK_def,captures_def,used_def] >>
 conj_tac >- metis_tac [join_extends,related_proc] >>
 irule install >> simp []
QED
Theorem reentry:
 paired C R w t ∧ related R (Proc i) (Proc j) ⇒
 ∃x y. ALOOKUP w.heap i = SOME x ∧ ALOOKUP t.heap j = SOME y ∧ C R x y
Proof
 PURE_ONCE_REWRITE_TAC [related_cases] >> simp [paired_def] >> metis_tac []
QED
Theorem cannot_merge:
 i ≠ k ⇒ ¬bij (join (join R i j) k j)
Proof simp [bij_def,join_def] >> metis_tac []
QED
Theorem renumber:
 bij (join (λi j. F) 2 0) ∧ related (join (λi j. F) 2 0) (Proc 2) (Proc 0)
Proof simp [bij_def,join_def] >> irule related_proc >> simp [join_def]
QED

(* A label identifies a closed site. Capturing allocations use fresh links. *)
Definition origins_def:
 origins (left:num -> datum) (right:num -> datum) i j ⇔
    ∃s z. i = 2*s ∧ j = 2*z ∧ left s = right z
End
Theorem origin_bijection:
 (∀s z. left s = left z ⇒ s = z) ∧
 (∀s z. right s = right z ⇒ s = z) ⇒ bij (origins left right)
Proof
 simp [bij_def,origins_def] >> rpt strip_tac >> gvs [] >> metis_tac []
QED
Theorem closed_compatible:
 bij (origins left right) ∧ left s = right z ⇒
 compatible (origins left right) (2*s) (2*z)
Proof
 strip_tac >> irule reuse_compatible >> simp [origins_def]
QED
val _=export_theory();

