val pruneSubset30=prove(
 “∀ps xs x. MEM x (prune ps xs) ⇒ MEM x xs”,
 Induct >> Cases_on ‘xs’ >> simp [prune_def] >> rw [] >> metis_tac []);
val pruneNames30=prove(
 “∀ps vs. ALL_DISTINCT vs ⇒ ALL_DISTINCT (prune ps vs) ∧
 prune ps (MAP Sym vs)=MAP Sym (prune ps vs)”,
 Induct >> Cases_on ‘vs’ >> simp [prune_def] >> rw [] >> metis_tac [pruneSubset30]);
val shape30=Define ‘shape30 (k,v,y,c:datum) ⇔
 ∃i ps vs seed. k=enc [Sym i;enc ps] ∧ LIST_REL holds ps seed ∧
 LENGTH vs=LENGTH ps ∧ ALL_DISTINCT vs ∧ v=formalsE (prune ps vs)’;
val signedShape30=prove(
 “specWF i ∧ signedG i row ⇒ shape30 row”,
 PairCases_on ‘row’ >> simp [signedG_def,shape30] >> strip_tac >>
 drule_all sourceDistinct >> strip_tac >> fs [specLegalRow_def] >>
 metis_tac [pruneNames30,formalsE_def]);
val wf30=Define ‘residualWF r ⇔ ∃rs. r=bodiesI rs ∧
 ALL_DISTINCT (MAP FST rs) ∧ EVERY shape30 rs ∧
 (∀k v y c. MEM (k,v,y,c) rs ⇒ ∃xs. scan F y xs ∧ set xs ⊆ set (MAP FST rs)) ∧
 MEM (entry29 r) (MAP FST rs) ∧
 ALL_DISTINCT (MAP FST (dstJ (targetO r) r)) ∧
 ∃v b. ALOOKUP (dstJ (targetO r) r) (labelsJ r (entry29 r))=SOME ([v],b)’;
val labels30=prove(
 “∀rs. ALL_DISTINCT (MAP FST rs) ⇒ ALL_DISTINCT (MAP FST (dstJ g (bodiesI rs)))”,
 gen_tac >> simp [entries_eqJ,ranksJ] >> strip_tac >> irule uniqueJ >> simp [] >> metis_tac [injectJ]);
val unary30=prove(
 “specWF i ∧ specOnline i p r d ⇒ ∃v b.
 ALOOKUP (dstJ (targetO r) r) (labelsJ r (entry29 r))=SOME ([v],b)”,
 strip_tac >> drule_all residual_entry >> strip_tac >>
 mp_tac (Q.SPECL [‘i’,‘p’,‘r’,‘d’,‘sourceO’,‘targetO r’] full_driverJ) >>
 simp [linkJ_def,rootKey_def,quoteD_def,enc_def] >> metis_tac []);
val rows30=prove(
 “∀i p r d. specWF i ∧ specOnline i p r d ⇒ residualWF r”,
 rpt gen_tac >> strip_tac >> drule_all universal_rowsG >> strip_tac >>
 drule_all structural_graphF >> simp [specUniqueTargets_def] >> strip_tac >>
 ‘rs'=rs''’ by metis_tac [zip_exactG,optionTheory.SOME_11] >>
 drule_all unary30 >> drule_all residual_entry >> rpt strip_tac >>
 simp [wf30] >> qexists_tac ‘rs'’ >> fs [EVERY_MEM] >> metis_tac [signedShape30,labels30]);
