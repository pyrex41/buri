val _=new_theory "AtlasCheck";
val selectSite=prove(
 “specWF p ∧ goodF p k h (v,y,c,xs) ⇒ belongsI (defsE p) k y”,
 simp [specWF_def,goodF_def,acalls_def,yields_def] >> rpt strip_tac >>
 first_x_assum (qspec_then ‘b’ mp_tac) >> simp [] >> strip_tac >>
 drule_all selectI >> simp [item_def] >> metis_tac []);
val entryFacts=prove(
 “specWF p ∧ specEntry p s r d ⇒ specSitesResolved p r d ∧
 ∃checks. zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedK (linkO p r d) p) checks”,
 simp [specEntry_def] >> strip_tac >>
 ‘EVERY (signedG p) (tuplesF p out)’ by
 (simp [tuplesF_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> rpt gen_tac >> pairarg_tac >> simp [] >> metis_tac [signatureG]) >>
 ‘linkedI (defsE p) r d’ by
 (simp [linkedI_def] >> qexists_tac ‘tuplesF p out’ >> simp [tuplesF] >>
  simp [tuplesF_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> rpt gen_tac >> PairCases_on ‘y’ >> gvs [] >> metis_tac [selectSite]) >>
 ‘tableI (defsE p)=p’ by (fs [specWF_def] >> simp []) >>
 conj_tac >- metis_tac [graphI,specSitesResolved_def] >>
 ‘zipG r d = SOME (tuplesF p out)’ by metis_tac [zip_exactG,tuplesF] >>
 metis_tac [buildK]);
val complete32=prove(
 “specUniqueTargets k.rawH k.whyH ∧
 zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ MEM ((key,v,y,c),P) checks ⇒
 reachL k F y ∧ MEM (key,v,y,c) (MAP FST checks) ∧ ALL_DISTINCT (MAP FST (MAP FST checks))”,
 strip_tac >> qpat_x_assum ‘specUniqueTargets _ _’ (strip_assume_tac o REWRITE_RULE [specUniqueTargets_def]) >> ‘rs'=MAP FST checks’ by metis_tac [zip_exactG,optionTheory.SOME_11] >> gvs [] >>
 ‘MEM (key,v,y,c) (MAP FST checks)’ by (simp [MEM_MAP] >> qexists_tac ‘((key,v,y,c),P)’ >> simp []) >>
 simp [reachL_def,zip_exactG] >> res_tac >> fs [pred_setTheory.SUBSET_DEF] >> metis_tac []);
val exact32=prove(
 “specUniqueTargets r d ∧ zipG r d=SOME recs ∧ MEM (key,v,y,c) recs ⇒
 ALOOKUP (dstJ g r) (labelsJ r key)=SOME (formJ v,g (labelsJ r) key y)”,
 simp [specUniqueTargets_def] >> strip_tac >> gvs [zip_exactG] >> irule targetJ >> metis_tac []);
val reduce32=prove(
 “specUniqueTargets r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc ps],enc (prune ps (MAP Sym xs)),y,c) recs ∧
 ALOOKUP (defsE p) i=SOME (formalsE xs,e) ∧ LENGTH xs=LENGTH ps ⇒
 (alignedK (linkJ f g p r d) ((enc [Sym i;enc ps],enc (prune ps (MAP Sym xs)),y,c),P) ⇔
 lowerK (linkJ f g p r d) xs ps F y (f i e) (g (labelsJ r) (enc [Sym i;enc ps]) y) P)”,
 strip_tac >> drule_all exact32 >> disch_then (qspec_then ‘g’ mp_tac) >>
 simp [prunedJ] >> strip_tac >>
 ‘ALOOKUP (srcJ f p) i=SOME (xs,f i e)’ by (simp [srcJ_def] >> irule sourceJ >> simp []) >> simp [alignedK_def,linkJ_def]);
