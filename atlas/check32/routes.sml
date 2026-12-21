val signed32=prove(
 “specWF p ∧ specEntry p s r d ⇒ ∃rows. zipG r d=SOME rows ∧ EVERY (signedG p) rows ∧ MEM (rootKey s) (MAP FST rows)”,
 simp [specEntry_def] >> strip_tac >> qexists_tac ‘tuplesF p out’ >>
 ‘EVERY (signedG p) (tuplesF p out)’ by
 (simp [tuplesF_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> rpt gen_tac >> pairarg_tac >> simp [] >> metis_tac [signatureG]) >>
 simp [tuplesF] >> conj_tac >- metis_tac [zip_exactG,tuplesF] >>
 simp [MEM_MAP] >> metis_tac [pairTheory.FST]);
val universal_rowsG32=prove(
 “∀p s r d. specWF p ∧ specEntry p s r d ∧ specUniqueTargets r d ⇒ ∃rs.
 zipG r d = SOME rs ∧ EVERY (signedG p) rs ∧ ALL_DISTINCT (MAP FST rs) ∧
 MEM (rootKey s) (MAP FST rs) ∧
 ∀k v y c. MEM (k,v,y,c) rs ⇒ ∃xs. scan F y xs ∧ set xs ⊆ set (MAP FST rs)”,
 rpt gen_tac >> strip_tac >> drule_all signed32 >> strip_tac >>
 qpat_x_assum ‘specUniqueTargets _ _’ (strip_assume_tac o REWRITE_RULE [specUniqueTargets_def]) >>
 gvs [zip_exactG] >> metis_tac []);
val coverageJ32=prove(“
 specWF p ∧ specEntry p s r d ∧ specUniqueTargets r d ⇒
 ∃recs. zipG r d=SOME recs ∧ ALL_DISTINCT (MAP FST recs) ∧
 MEM (rootKey s) (MAP FST recs) ∧ EVERY (coveredJ (linkJ f g p r d)) (MAP FST recs)
”,
 strip_tac >> drule_all universal_rowsG32 >> strip_tac >>
 qpat_x_assum ‘specUniqueTargets _ _’ mp_tac >> simp [specUniqueTargets_def] >> strip_tac >>
 gvs [zip_exactG] >> simp [EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
 rpt gen_tac >> PairCases_on ‘y’ >> simp [] >> fs [EVERY_MEM] >> metis_tac [oneJ]
);
val edge_readyJ32=prove(“
 specWF p ∧ specEntry p s r d ∧ specUniqueTargets r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧ LENGTH vals=LENGTH ps ⇒
 historyJ (Sym i) (LENGTH vals) (enc hist) ∧
 ∃xs a b. ALOOKUP (srcJ f p) i=SOME (xs,a) ∧ LENGTH xs=LENGTH ps ∧
 ALOOKUP (dstJ g r) (labelsJ r (enc [Sym i;enc ps]))=SOME (prune ps xs,b)
”,
 strip_tac >> drule_all universal_rowsG32 >> strip_tac >> gvs [] >>
 mp_tac (Q.INST [‘p’|->‘p’,‘s’|->‘s’,‘r’|->‘r’,‘d’|->‘d’,‘f’|->‘f’,‘g’|->‘g’] coverageJ32) >>
 simp [] >> strip_tac >>
 ‘coveredJ (linkJ f g p r d) (enc [Sym i;enc ps])’ by metis_tac [EVERY_MEM] >>
 fs [coveredJ_def,linkJ_def] >>
 simp [historyJ_def] >> qexists_tac ‘signaturesE (defsE p)’ >>
 ‘ALL_DISTINCT (MAP FST (defsE p))’ by (fs [specWF_def] >> simp []) >>
 simp [arityE] >> fs [MEM_MAP,EVERY_MEM] >> PairCases_on ‘y’ >> gvs [] >>
 res_tac >> fs [signedG_def,formalsE_def] >> gvs [] >> metis_tac [signatureE]
);
val routingL32=prove(“
 specWF p ∧ specEntry p s r d ∧ specUniqueTargets r d ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) h ∧
 reachL (linkJ f g p r d) F (edgeD (Sym i) qs vals why) ∧ LIST_REL literalOnlyE vals qs ⇒
 reachL (linkJ f g p r d) T (enc vals) ∧ alignCallK (linkJ f g p r d) (enc h) i qs
”,
 strip_tac >> drule_all edgeL >> strip_tac >> simp [alignCallK_def] >>
 ‘LENGTH vals=LENGTH qs’ by metis_tac [LIST_REL_LENGTH] >>
 fs [linkJ_def] >> drule_all edge_readyJ32 >> simp [] >> metis_tac []
);
