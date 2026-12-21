(* The raw schema is false for every checker implying the frozen graph property. *)
val refute28=prove(
 “∀check. (∀p s r d. check p s r d ⇒
    let k=linkO p r d in closedBound k.srcH k.dstH (netH k)) ⇒
 ¬(∀p s. specWF p ⇒ ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧ check p s r d)”,
 gen_tac >> strip_tac >> strip_tac >>
 strip_assume_tac (SIMP_RULE (srw_ss()) [linkedL_def,linkJ_def] (MATCH_MP blockedN (Q.SPEC ‘Nil’ concrete28))) >>
 qpat_x_assum ‘∀p s. specWF p ⇒ _’ (qspecl_then [‘sourceL (Sym 901)’,‘Nil’] (fn th => strip_assume_tac (MP th (CONJUNCT1 (Q.SPEC ‘Nil’ witness28))))) >>
 fs [linkO_def,linkJ_def] >> metis_tac []);
val rawFalse28=MATCH_MP (Q.SPEC ‘specCheck’ refute28) sound28;
val rawIssue28=prove(
 “specWF p ∧ specOnline p s r d ⇒
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d ∧
 ∃checks. zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedK (linkO p r d) p) checks”,
 strip_tac >> mp_tac (Q.SPECL [‘linkO p r d’,‘p’,‘s’] driverK) >>
 simp [linkO_def,linkJ_def] >> metis_tac []);
val rawTotal28=prove(
 “∀p s. specWF p ⇒ ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧
   specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d ∧
   ∃checks. zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedK (linkO p r d) p) checks”,
 rpt strip_tac >> mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
 qexistsl_tac [‘recordsD (formF p) (bodyF p) out’,‘certs5 (proofF p) out’] >>
 simp [] >> irule rawIssue28 >> simp []);
val admission28=prove(
 “allocationWF p ∧ specWF p ∧ ALOOKUP (defsE p) i=SOME (formalsE vs,e) ⇒
 checkedM (Sym 901) (Sym 902) F e ∧ scopedI (defsE p) vs e”,
 strip_tac >> ‘MEM (i,formalsE vs,e) (defsE p)’ by metis_tac [ALOOKUP_MEM] >>
 conj_tac >- (fs [admissible28,EVERY_MEM] >> metis_tac [rowM_def]) >>
 fs [specWF_def] >> gvs [] >> res_tac >> gvs [] >> fs [formalsE_def] >>
 metis_tac [formalsE_def,formalsJ]);
