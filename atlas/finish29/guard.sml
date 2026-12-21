val stepBoundT=prove(“closedBound p q N ∧ reentryT (certBound p q N) p q n ∧
 (∀m. m ≤ n ⇒ ∀l a r b. certBound p q N l a r b ⇒ timedT (certBound p q N) p q m l a r b) ⇒
 ∀l a r b. certBound p q N l a r b ⇒ timedT (certBound p q N) p q (SUC n) l a r b
”,
 strip_tac >>
 ‘∀l a r b. certBound p q N l a r b ⇒ timedT (certBound p q N) p q n l a r b’ by metis_tac [LESS_EQ_REFL] >>
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] certBound_strongind) >>
 rpt conj_tac >> rpt strip_tac >> fs [closedBound_def]
 >- (irule dispatchBoundKT >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule dispatchEnvHT >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule dispatchGT >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule mixed_callFT >> qexistsl_tac [‘a’,‘b’,‘ctx’,‘obs’,‘pat’,‘pf’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule callCT >> reverse conj_tac >- metis_tac [] >> qexistsl_tac [‘a’,‘b’,‘ctx’,‘pat’,‘pf’,‘xs’,‘ys’] >>
     simp [] >> metis_tac [])
 >- metis_tac [pureT]
 >- (irule prune_call6T >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [])
 >- (irule specialized_callT >> metis_tac [])
 >- metis_tac [pure_selectT]
 >- (rw [timedT] >> irule stepTT >> BETA_TAC >>
     imp_res_tac leaf_eval >> simp [] >> irule constT >> simp [agrees_def])
 >- metis_tac [timed_pairT]
 >- metis_tac [timed_primT]
 >- metis_tac [timed_seqT]
 >- metis_tac [timed_branchT]
 >- metis_tac [timed_localT]
 >- (rw [timedT] >> irule stepTT >> simp [evalK_def] >>
     irule constT >> irule allocate_sim >> simp [allocOK_def,opens_def])
 >- (rw [timedT] >> irule stepTT >> simp [evalK_def] >>
     irule constT >> irule allocate_sim >> simp [allocOK_def,opens_def])
 >- metis_tac [timed_invokeT]
 >- (irule timed_callT >> metis_tac [])
 >- (irule timed_fixedT >> metis_tac [])
 >- (irule (SIMP_RULE std_ss [] (Q.INST [‘test’|->‘T’] timed_selectT)) >> metis_tac [])
 >- (irule (SIMP_RULE std_ss [] (Q.INST [‘test’|->‘F’] timed_selectT)) >> metis_tac [])
 >- metis_tac [marker_readT]
 >- metis_tac [marker_letT]
 >- metis_tac [timed_trapT]
 >- metis_tac [timed_enterT,reentryT]
 >- (rw [timedT] >> irule stepTT >> simp [evalK_def] >> metis_tac [timedT])
 >- (rw [timedT] >> irule stepTT >> simp [evalK_def] >> metis_tac [timedT])
 >- metis_tac [delay_viewT]
 >- (irule timed_dropT >> metis_tac [])
 >> rw [timedT] >> irule stepTT >> simp [evalK_def] >>
 bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> irule constT >> simp [agrees_def,bad_def]);
val guardedBoundT=prove(“closedBound p q N ⇒
 ∀n. (∀l a r b. certBound p q N l a r b ⇒ timedT (certBound p q N) p q n l a r b) ∧
     reentryT (certBound p q N) p q n
”,
 strip_tac >> completeInduct_on ‘n’ >> Cases_on ‘n’ >> fs [GSYM LESS_EQ_IFF_LESS_SUC] >- simp [idleT,reentryT] >>
 metis_tac [LESS_EQ_REFL,timed_enterT,stepBoundT]);
