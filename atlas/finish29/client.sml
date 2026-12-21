val cover29=prove(
 “∀p s r d. specWF p ∧ specOnline p s r d ⇒ coveredJ (linkO p r d) (rootKey s)”,
 rpt strip_tac >> simp [linkO_def] >>
 mp_tac (Q.INST [‘f’|->‘sourceO’,‘g’|->‘targetO r’] coverageJ) >>
 simp [EVERY_MEM] >> metis_tac []);
val execution29=prove(
 “∀p s r d x. specWF p ∧ specOnline p s r d ⇒
 let k=linkO p r d in
 ∃u v a b. netH k [(u,s);(v,x)] a [(v,x)] b ∧
 specRun p [s;x]=(k.srcH,λn. evalK k.srcH n [(u,s);(v,x)] a initial) ∧
 specRun r [x]=(k.dstH,λn. evalK k.dstH n [(v,x)] b initial)”,
 rpt gen_tac >> strip_tac >> drule_all cover29 >> strip_tac >>
 drule root_coverageJ >> strip_tac >> drule_all residualEntry29 >> strip_tac >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> qexistsl_tac [‘u’,‘v’,‘a’,‘b’] >>
 fs [run29,goK_def,linkO_def,linkJ_def,rootKey_def,enc_def,quoteD_def]);
val preservation29=prove(
 “∀p s r d. specWF p ∧ specOnline p s r d ∧ specCheck p s r d ⇒
 ∀x. specObsEq (specRun p [s;x]) (specRun r [x])”,
 rpt strip_tac >> drule_all execution29 >> disch_then (qspec_then ‘x’ mp_tac) >>
 drule check_implies_closedBound >> simp [] >> rpt strip_tac >> simp [obs29] >>
 conj_tac >- (irule clientsBound >> qexists_tac ‘netH (linkO p r d)’ >> metis_tac [closedBound_def,initial_related]) >>
 irule prefixesBound >> qexists_tac ‘netH (linkO p r d)’ >> metis_tac [closedBound_def,initial_related]);
val universal29=prove(
 “∀p s. allocationWF p ⇒ ∃r d. (∀a b. specOnline p s a b ⇔ a = r ∧ b = d) ∧ specCheck p s r d ∧ (∀x. specObsEq (specRun p [s;x]) (specRun r [x]))”,
 rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [‘p’,‘s’] unconditional_certificate_issuance) >>
 simp [] >> strip_tac >> qexistsl_tac [‘r’,‘d’] >> simp [] >>
 metis_tac [preservation29,allocationWF_def]);
val public29=prove(
 “∀src p s. publicO src=SOME p ⇒ ∃r d. (∀a b. specOnline p s a b ⇔ a = r ∧ b = d) ∧ specCheck p s r d ∧ (∀x. specObsEq (specRun p [s;x]) (specRun r [x]))”,
 metis_tac [universal29,public_allocationWF]);
val raw29=prove(
 “¬(∀p s. specWF p ⇒ ∃r d. (∀a b. specOnline p s a b ⇔ a = r ∧ b = d) ∧ specCheck p s r d ∧ (∀x. specObsEq (specRun p [s;x]) (specRun r [x])))”,
 strip_tac >> mp_tac raw_issuance_false >> simp [] >> metis_tac []);
