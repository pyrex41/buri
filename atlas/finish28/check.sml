(* Acceptance depends on the supplied pair and its derivations.
   Neither evaluation of the driver nor semantic closure is a premise. *)
val check28=Define ‘specCheck p s r d ⇔ alignedRowsO p r d ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d’;
val admissible28=Define ‘allocationWF p ⇔ specWF p ∧
 EVERY (rowM (Sym 901) (Sym 902)) (defsE p)’;
val sound28=prove(
 “∀p s r d. specCheck p s r d ⇒
   let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 simp [check28,alignedRowsO_def] >> rpt strip_tac >>
 ‘(linkO p r d).rawH=r ∧ (linkO p r d).whyH=d’ by simp [linkO_def,linkJ_def] >>
 metis_tac [graphK]);
val publicWF28=prove(
 “∀src p. publicO src=SOME p ⇒ allocationWF p”,
 rpt strip_tac >> drule publicWFO >> simp [admissible28] >> strip_tac >>
 fs [publicO_def,correspondenceO] >> gvs [] >>
 mp_tac (Q.INST [‘site’|->‘siteO’,‘sh’|->‘Sym 901’,‘fr’|->‘Sym 902’,‘ds’|->‘normalizeO src’] acceptedAllocationM) >>
 simp [distinctO]);
val public28=prove(
 “∀src p s. publicO src=SOME p ⇒ ∃r d.
 (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧ specCheck p s r d”,
 simp [check28] >> metis_tac [public_total_graph]);
val concrete28=prove(
 “∀s. shapesL sourceO (targetO (resultL (Sym 901) s)) (Sym 901) s
 (codeD (enc [Sym 2])) (Lam (codeD (enc [Sym 2])) (SOME 57) (Lit s))”,
 simp [shapesL_def,sourceO_def,targetO_def,bodyL_def,literalLamL_def,quoteD_def,enc_def] >> dec);
val witness28=prove(
 “∀s. specWF (sourceL (Sym 901)) ∧ ¬allocationWF (sourceL (Sym 901)) ∧
 specOnline (sourceL (Sym 901)) s (resultL (Sym 901) s) (traceL (Sym 901)) ∧
 ¬specCheck (sourceL (Sym 901)) s (resultL (Sym 901) s) (traceL (Sym 901))”,
 gen_tac >> mp_tac (MATCH_MP blockedN (Q.SPEC ‘s’ concrete28)) >>
 simp [linkedL_def,linkJ_def] >> strip_tac >> simp [] >> conj_tac
 >- (simp [admissible28,sourceL_def,rowM_def,rejectPolicyN]) >>
 strip_tac >> drule sound28 >> simp [linkO_def,linkJ_def]);
