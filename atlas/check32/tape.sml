val logical32=prove(
 “∀p s r d. allocationWF p ⇒
 (specCheck p s r d ⇔ specEntry p s r d ∧ specUniqueTargets r d)”,
 simp [specCheck_def] >> metis_tac [align32,entryFacts,allocationWF_def]);
val legalRow32=prove(
 “goodF p k h (v,y,c,xs) ⇒ HelpersE$legal (signaturesE (defsE p)) k ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) (pathF p k h)”,
 simp [goodF_def,specLegalRow_def,formalsE_def] >> strip_tac >>
 drule signatureE >> simp [HelpersETheory.legal_def] >> metis_tac []);
val clean32=Define ‘clean32 p (k,h) =
 (k,if LENGTH h < LENGTH (rowsF (defsE p)) then h else MAP (λx. k) h)’;
val cleaned32=prove(
 “specWF p ∧ goodF p k h (v,y,c,xs) ⇒
 clean32 p (k,h) ∈ domainF p ∧
 formF p k (SND (clean32 p (k,h)))=v ∧ bodyF p k (SND (clean32 p (k,h)))=y ∧
 proofF p k (SND (clean32 p (k,h)))=c”,
 strip_tac >> drule legalRow32 >> strip_tac >>
 ‘clean32 p (k,h) ∈ domainF p’ by
 (fs [clean32,domainF_def,pathF_def] >> rw [] >> fs [EVERY_MEM,MEM_MAP] >> metis_tac []) >>
 ‘FST (clean32 p (k,h))=k ∧ pathF p k (SND (clean32 p (k,h)))=pathF p k h’ by
 (Cases_on ‘LENGTH h < LENGTH (rowsF (defsE p))’ >> simp [clean32,pathF_def]) >>
 ‘(k,SND (clean32 p (k,h))) ∈ domainF p’ by metis_tac [pairTheory.PAIR] >>
 drule_all chosenF >> simp [goodF_def] >> strip_tac >>
 fs [goodF_def] >> imp_res_tac Work5Theory.w_unique_call >> fs [item_def,enc_def]);
val normalized32=prove(
 “∀out. specWF p ∧
 (∀k h. MEM (k,h) out ⇒ goodF p k h (formF p k h,bodyF p k h,proofF p k h,nextF p k h)) ⇒
 recordsD (formF p) (bodyF p) (MAP (clean32 p) out)=recordsD (formF p) (bodyF p) out ∧
 certs5 (proofF p) (MAP (clean32 p) out)=certs5 (proofF p) out ∧
 EVERY (λz. z ∈ domainF p) (MAP (clean32 p) out)”,
 Induct >> simp [] >> gen_tac >> PairCases_on ‘h’ >>
 simp [recordsD_def,certs5_def] >> strip_tac >>
 ‘goodF p h0 h1 (formF p h0 h1,bodyF p h0 h1,proofF p h0 h1,nextF p h0 h1)’ by metis_tac [] >>
 drule_all cleaned32 >> strip_tac >> res_tac >>
 ‘FST (clean32 p (h0,h1))=h0’ by simp [clean32] >>
 Cases_on ‘clean32 p (h0,h1)’ >> gvs [recordsD_def,certs5_def] >> metis_tac []);
val tape32=Define ‘tape32 p s r d out ⇔ MEM (rootKey s,[]) out ∧
 EVERY (λz. z ∈ domainF p) out ∧
 r=recordsD (formF p) (bodyF p) out ∧ d=certs5 (proofF p) out’;
val entry32=prove(
 “specWF p ⇒ (specEntry p s r d ⇔ ∃out. tape32 p s r d out)”,
 simp [specEntry_def,tape32] >> strip_tac >> eq_tac >> strip_tac
 >- (qexists_tac ‘MAP (clean32 p) out’ >> conj_tac
     >- (simp [MEM_MAP] >> qexists_tac ‘(rootKey s,[])’ >> simp [clean32]) >>
     metis_tac [normalized32]) >>
 qexists_tac ‘out’ >> fs [EVERY_MEM] >> metis_tac [chosenF]);
val closed32=Define ‘closed32 p out ⇔ ALL_DISTINCT (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (nextF p k h) ⊆ set (MAP FST out)’;
val targets32=prove(
 “specWF p ∧ tape32 p s r d out ⇒ (specUniqueTargets r d ⇔ closed32 p out)”,
 simp [tape32,closed32,specUniqueTargets_def,EVERY_MEM] >> strip_tac >>
 ‘zipG r d=SOME (tuplesF p out)’ by metis_tac [tuplesF,zip_exactG] >>
 eq_tac >> strip_tac
 >- (‘rs'=tuplesF p out’ by metis_tac [zip_exactG,optionTheory.SOME_11] >>
     pop_assum SUBST_ALL_TAC >> RULE_ASSUM_TAC (REWRITE_RULE [tuplesF]) >> simp [] >> rpt strip_tac >>
     ‘MEM (k,formF p k h,bodyF p k h,proofF p k h) (tuplesF p out)’ by
       (simp [tuplesF_def,MEM_MAP] >> qexists_tac ‘(k,h)’ >> simp []) >>
     ‘(k,h) ∈ domainF p’ by metis_tac [] >> drule_all chosenF >>
     simp [goodF_def] >> metis_tac [scan_uniqueF]) >>
 qexists_tac ‘tuplesF p out’ >> simp [tuplesF] >>
 rpt gen_tac >> simp [tuplesF_def,Once MEM_MAP,PULL_EXISTS] >>
 gen_tac >> PairCases_on ‘y'’ >> simp [] >> strip_tac >> gvs [] >>
 qexists_tac ‘nextF p k y'1’ >> ‘(k,y'1) ∈ domainF p’ by metis_tac [] >>
 drule_all chosenF >> simp [goodF_def] >> metis_tac []);
val characterization32=prove(
 “∀p s r d. allocationWF p ⇒
 (specCheck p s r d ⇔ ∃out. tape32 p s r d out ∧ closed32 p out)”,
 metis_tac [logical32,entry32,targets32,allocationWF_def]);
