open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory;
open rich_listTheory ProducingTheory CoreReadTheory RawTheory ActiveKeysTheory ActiveSearchTheory FrontierTheory GrammarTheory KeyReplayTheory DerivationsTheory;
val _=new_theory "Reconstruct";
Definition prepend_def:
 prepend a (xs:datum list option) = OPTION_MAP (CONS a) xs
End
Definition rebuild_def:
 (rebuild [] vs = if vs=[] then SOME [] else NONE) ∧
 (rebuild (p::ps) vs =
   if staticD p then prepend (leftD (rightD p)) (rebuild ps vs)
   else case vs of [] => NONE | v::rest => prepend v (rebuild ps rest))
End
Theorem rebuild_pruned:
 ∀ps vs. LIST_REL holds ps vs ⇒ rebuild ps (prune ps vs) = SOME vs
Proof
 Induct >> Cases_on ‘vs’ >> simp [rebuild_def,prune_def] >> rpt strip_tac >>
 qpat_x_assum ‘holds _ _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [holds_cases]) >>
 gvs [prune_def,rebuild_def,staticD_def,quoteD_def,shapeD_def,prepend_def,leftD_def,rightD_def]
QED
Theorem exact_consumption:
 ∀ps ds vs. rebuild ps ds = SOME vs ⇒ prune ps vs = ds ∧ LENGTH vs = LENGTH ps
Proof
 Induct >> simp [rebuild_def,prune_def] >> rpt gen_tac >> Cases_on ‘staticD h’ >>
 simp [prepend_def] >> Cases_on ‘ds’ >> simp [prepend_def] >>
 simp [optionTheory.OPTION_MAP_EQ_SOME] >> rpt strip_tac >> gvs [prune_def] >> metis_tac []
QED
Definition restore_def:
 restore ps ds = case rebuild ps ds of NONE => NONE
  | SOME vs => if LIST_REL holds ps vs then SOME vs else NONE
End
Theorem restore_exact:
 restore ps ds = SOME vs ⇔ LIST_REL holds ps vs ∧ ds = prune ps vs
Proof
 eq_tac >- (simp [restore_def] >> REPEAT CASE_TAC >> fs [] >> rw [] >> metis_tac [exact_consumption]) >>
 rw [restore_def] >> simp [rebuild_pruned]
QED
Theorem key_environment:
 ∀xs ps vs. LENGTH xs = LENGTH ps ∧ LIST_REL holds ps vs ⇒
 parametersD (formals xs) (enc ps) (formals (prune ps xs)) ∧
 OPTION_MAP (λargs. ZIP (xs,args)) (restore ps (prune ps vs)) = SOME (ZIP (xs,vs))
Proof
 rpt strip_tac >- metis_tac [prune_parameters] >>
 ‘restore ps (prune ps vs) = SOME vs’ by simp [restore_exact] >> simp []
QED


Theorem transport_pattern:
 ∀p v. holds p v ⇒ ∀u. related R v u ⇒
 ∃q. holds q u ∧ related R p q ∧ (staticD p ⇔ staticD q)
Proof
 ho_match_mp_tac holds_ind >> rpt conj_tac >> rpt strip_tac
 >- (qexists_tac ‘Sym 9’ >> simp [holds_any,related_sym])
 >- (qexists_tac ‘quoteD u’ >> simp [holds_literal,staticD_def] >>
     simp [quoteD_def,related_pair,related_sym,related_nil])
 >> pop_assum (mp_tac o PURE_ONCE_REWRITE_RULE [related_cases]) >> simp [] >>
 rpt strip_tac >> res_tac >>
 metis_tac [holds_pair,shapeD_def,related_pair,related_sym,related_nil,dynamic_keys]
QED
Theorem rebuild_related:
 ∀ps vs us. LIST_REL holds ps vs ∧ LIST_REL (related R) vs us ⇒
 ∃qs. LIST_REL (related R) ps qs ∧ LIST_REL holds qs us ∧ LIST_REL (related R) (prune ps vs) (prune qs us) ∧
      restore ps (prune ps vs) = SOME vs ∧ restore qs (prune qs us) = SOME us
Proof
 Induct >> Cases_on ‘vs’ >> Cases_on ‘us’ >> simp [prune_def,restore_exact] >>
 rpt strip_tac >> res_tac >>
 ‘∃q. holds q h' ∧ related R h'' q ∧ (staticD h'' ⇔ staticD q)’ by metis_tac [transport_pattern] >>
 qexists_tac ‘q::qs’ >> Cases_on ‘staticD q’ >> fs [prune_def]
QED
Theorem every_key:
 legal sigs k ⇒
 ∃f ps. k = enc [f;enc ps] ∧ MEM (f,LENGTH ps) sigs ∧
 (∀vs ds. restore ps ds = SOME vs ⇔ LIST_REL holds ps vs ∧ ds = prune ps vs) ∧
 (∀vs. LIST_REL holds ps vs ⇒ rebuild ps (prune ps vs) = SOME vs)
Proof simp [legal_def] >> metis_tac [restore_exact,rebuild_pruned]
QED
Theorem selected_rebuild:
 EVERY (ancestor f ps) (k::h) ∧ LIST_REL holds ps ys ∧
 LIST_REL (λx p. wcalls [T;T;F;T;F;T] [x] p) xs ps ⇒
 ∃rs why. wcalls [T;F;F;F;T;T] [f;enc xs;enc (k::h)] (edgeD f rs xs why) ∧
     LIST_REL retains ps rs ∧ MEM why [Sym 32;Sym 72;Sym 82] ∧
     restore rs (prune rs ys) = SOME ys
Proof
 strip_tac >> drule_all enter_ok >> strip_tac >>
 qexistsl_tac [‘rs'’,‘why’] >> simp [restore_exact]
QED

Theorem generic_rebuild:
 ∀vs. restore (REPLICATE (LENGTH vs) (Sym 9)) vs = SOME vs
Proof
 Induct >> fs [restore_exact,prune_def,REPLICATE,holds_any]
QED
Theorem blanks_rebuild:
 ∀vs. blanks (LENGTH vs) = enc (REPLICATE (LENGTH vs) (Sym 9)) ∧
   restore (REPLICATE (LENGTH vs) (Sym 9)) vs = SOME vs
Proof Induct >> simp [blanks_def,enc_def,generic_rebuild]
QED
val _=export_theory();
