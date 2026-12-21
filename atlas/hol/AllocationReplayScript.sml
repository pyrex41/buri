open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory;
open rich_listTheory ProducingTheory CoreReadTheory RawTheory ActiveKeysTheory ActiveSearchTheory FrontierTheory GrammarTheory KeyReplayTheory DerivationsTheory;
open WorldLogicTheory ReconstructTheory AllocationKeysTheory; val _=new_theory "AllocationReplay";
Theorem online_selected_rebuild:
 EVERY (ancestor f ps) (k::h) ∧ LIST_REL holds ps ys ∧
 LIST_REL (λx p. acalls [T;T;F;T;F;T] [x] p) xs ps ⇒
 ∃rs why. acalls [T;F;F;F;T;T] [f;enc xs;enc (k::h)] (edgeD f rs xs why) ∧
     LIST_REL retains ps rs ∧ MEM why [Sym 32;Sym 72;Sym 82] ∧
     restore rs (prune rs ys) = SOME ys
Proof
 strip_tac >> drule_all enter_ok >> strip_tac >>
 qexistsl_tac [‘rs'’,‘why’] >> simp [restore_exact]
QED
Theorem online_every_key:
 legal sigs key ⇒
 ∃f ps. key = enc [f;enc ps] ∧ MEM (f,LENGTH ps) sigs ∧
 (∀xs. LENGTH xs = LENGTH ps ⇒
  acalls [F;F;F;T;T;T] [enc xs;enc ps] (enc (prune ps xs)) ∧
  acalls [T;T;F;T;F;F] [enc xs;enc ps] (enc (prune ps xs))) ∧
 (∀vs ds. restore ps ds = SOME vs ⇔ LIST_REL holds ps vs ∧ ds = prune ps vs)
Proof
 simp [legal_def] >> rpt strip_tac >> qexistsl_tac [‘f’,‘ps’] >>
 simp [restore_exact] >> metis_tac [params_ok,actuals_ok]
QED
Theorem restored_alias:
 kr p q n R w t ∧ restore ps ds = SOME vs ∧ LIST_REL (related R) vs us ⇒
 ∃qs es. restore qs es = SOME us ∧ LIST_REL (related R) ds es ∧
   ∀i j. i < LENGTH vs ∧ j < LENGTH vs ⇒
      (EL i vs = EL j vs ⇔ EL i us = EL j us)
Proof
 simp [restore_exact] >> rpt strip_tac >> drule_all rebuild_related >> strip_tac >>
 qexists_tac ‘qs’ >> simp [] >> rpt strip_tac >>
 fs [LIST_REL_EL_EQN] >> metis_tac [kr_alias]
QED

Theorem functional_list:
 ∀xs ys zs. kr p q n R w t ∧ LIST_REL (related R) xs ys ∧ LIST_REL (related R) xs zs ⇒ ys = zs
Proof
 Induct >> Cases_on ‘ys’ >> Cases_on ‘zs’ >> simp [] >> metis_tac [kr_alias]
QED
Theorem restore_in_world:
 kr p q n R w t ∧ restore ps ds = SOME vs ∧ LIST_REL (related R) vs us ∧
 LIST_REL (related R) ps qs ∧ LIST_REL (related R) ds es ⇒
 restore qs es = SOME us
Proof
 simp [restore_exact] >> rpt strip_tac >> drule_all rebuild_related >> strip_tac >>
 metis_tac [functional_list]
QED

Theorem static_lift:
 holds a v ∧ staticD a ∧ related R a b ⇒
  ∃u. holds b u ∧ related R v u ∧ staticD b
Proof
 rw [Once holds_cases] >> gvs [quoteD_def] >>
 qpat_x_assum ‘related _ _ _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [related_cases]) >> gvs [] >>
 qpat_x_assum ‘related _ (Cell _ _) _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [related_cases]) >> gvs [] >>
 qpat_x_assum ‘related _ (Sym _) _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [related_cases]) >> gvs [] >>
 qpat_x_assum ‘related _ Nil _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [related_cases]) >> gvs [] >>
 gvs [GSYM quoteD_def] >> metis_tac [holds_literal,staticD_def]
QED
Theorem dynamic_lift:
 kr p q n R w t ∧ holds a v ∧ related R a b ∧ related R v u ⇒
 holds b u ∧ (staticD a ⇔ staticD b)
Proof metis_tac [kr_alias,transport_pattern]
QED
Theorem reconstruct_from_residual:
 ∀ps vs qs es. kr p q n R w t ∧ LIST_REL holds ps vs ∧
 LIST_REL (related R) ps qs ∧ LIST_REL (related R) (prune ps vs) es ⇒
 ∃us. restore qs es = SOME us ∧ LIST_REL (related R) vs us
Proof
 Induct >> Cases_on ‘vs’ >> Cases_on ‘qs’ >> simp [prune_def,restore_exact] >>
 rpt strip_tac >> Cases_on ‘staticD h''’ >> fs [prune_def]
 >- (drule_all static_lift >> strip_tac >> res_tac >> fs [restore_exact] >> qexists_tac ‘u::us’ >> simp [prune_def]) >>
 Cases_on ‘es’ >> fs [] >> drule_all dynamic_lift >> strip_tac >> res_tac >> fs [restore_exact] >>
 qexists_tac ‘h'''::us’ >> simp [prune_def]
QED

val _=export_theory();
