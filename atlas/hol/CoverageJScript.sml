open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
open VectorHTheory GatherITheory InvertTheory LexicalTheory ScopeETheory DriveETheory Work5Theory RulesETheory TotalETheory IssuedTheory;
open TreeHTheory;
open InductHTheory ForwardHTheory ScopeHTheory BlockHTheory;
open DriverJTheory ContextualJTheory;
open TablesJTheory;
val _=new_theory "CoverageJ";
Definition coveredJ_def:
 coveredJ k key ⇔ ∃i ps xs a b seed.
 key=enc [Sym i;enc ps] ∧ LENGTH xs=LENGTH ps ∧ LIST_REL holds ps seed ∧
 ALOOKUP k.srcH i=SOME (xs,a) ∧ ALOOKUP k.dstH (k.idsH i ps)=SOME (prune ps xs,b) ∧
 ∀vs. LIST_REL holds ps vs ⇒ netH k (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b
End
Theorem oneJ:
 ALL_DISTINCT (MAP FST recs) ∧ MEM (key,v,y,c) recs ∧ signedG p (key,v,y,c) ⇒
 coveredJ (linkJ f g p (bodiesI recs) (proofsI recs)) key
Proof
 simp [signedG_def,specLegalRow_def] >> rpt strip_tac >> gvs [] >>
 simp [coveredJ_def,linkJ_def] >>
 qexistsl_tac [‘vs’,‘f i e’,‘g (labelsJ (bodiesI recs)) (enc [Sym i;enc ps]) y’,‘seed’] >>
 simp [srcJ_def,sourceJ] >>
 drule_all targetJ >> disch_then (qspec_then ‘g’ mp_tac) >>
 simp [prunedJ] >> strip_tac >> simp [netH_def,graphG_def,zip_exactG] >>
 rpt strip_tac >> qexistsl_tac [‘i’,‘ps’,‘vs’,‘vs''’] >>
 simp [srcJ_def,sourceJ,MEM_MAP] >> qexists_tac ‘(enc [Sym i;enc ps],enc (prune ps (MAP Sym vs)),y,c)’ >> simp []
QED
Theorem coverageJ:
 specWF p ∧ specOnline p s r d ⇒
 ∃recs. zipG r d=SOME recs ∧ ALL_DISTINCT (MAP FST recs) ∧
 MEM (rootKey s) (MAP FST recs) ∧ EVERY (coveredJ (linkJ f g p r d)) (MAP FST recs)
Proof
 strip_tac >> drule_all universal_rowsG >> strip_tac >>
 drule_all structural_graphF >> simp [specUniqueTargets_def] >> strip_tac >>
 gvs [zip_exactG] >> simp [EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
 rpt gen_tac >> PairCases_on ‘y’ >> simp [] >> fs [EVERY_MEM] >> metis_tac [oneJ]
QED
Theorem root_coverageJ:
 coveredJ k (rootKey s) ⇒ ∃u v a b.
 ALOOKUP k.srcH 2=SOME ([u;v],a) ∧
 ALOOKUP k.dstH (k.idsH 2 [quoteD s;Sym 9])=SOME ([v],b) ∧
 ∀x. netH k [(u,s);(v,x)] a [(v,x)] b
Proof
 simp [coveredJ_def,rootKey_def,prove(“enc [Sym 8;z]=quoteD z”,simp [enc_def,quoteD_def])] >>
 rpt strip_tac >> Cases_on ‘xs’ >> fs [] >> Cases_on ‘t’ >> fs [] >> gvs [] >>
 fs [prune_def,staticD_def,quoteD_def] >> gen_tac >>
 first_x_assum (qspec_then ‘[s;x]’ mp_tac) >>
 simp [prune_def,staticD_def,quoteD_def,holds_any,REWRITE_RULE [quoteD_def] holds_literal]
QED
Theorem full_driverJ:
 ∀p s r d f g. specWF p ∧ specOnline p s r d ⇒
 let k=linkJ f g p r d in
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d ∧
 ∃checks u v a b. zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedJ k p) checks ∧
 EVERY (coveredJ k) (MAP FST (MAP FST checks)) ∧
 ALOOKUP k.srcH 2=SOME ([u;v],a) ∧
 ALOOKUP k.dstH (k.idsH 2 [quoteD s;Sym 9])=SOME ([v],b) ∧
 (∀x. netH k [(u,s);(v,x)] a [(v,x)] b) ∧
 (EVERY (localJ k) checks ⇒ closedEnv k.srcH k.dstH (netH k) ∧
  ∀x ks out. replay k.srcH (λn. evalK k.srcH n [(u,s);(v,x)] a initial) ks out ⇔
             replay k.dstH (λn. evalK k.dstH n [(v,x)] b initial) ks out)
Proof
 rpt gen_tac >> strip_tac >> BETA_TAC >>
 mp_tac (Q.SPECL [‘linkJ f g p r d’,‘p’,‘s’] driverJ) >>
 ‘(linkJ f g p r d).rawH=r ∧ (linkJ f g p r d).whyH=d’ by simp [linkJ_def] >>
 simp [] >> strip_tac >>
 mp_tac (Q.INST [‘f’|->‘f’,‘g’|->‘g’] coverageJ) >> simp [] >> strip_tac >> gvs [] >>
 ‘coveredJ (linkJ f g p r d) (rootKey s)’ by metis_tac [EVERY_MEM] >>
 drule root_coverageJ >> strip_tac >>
 qexistsl_tac [‘checks’,‘u’,‘v’,‘a’,‘b’] >> simp [] >>
 strip_tac >> gen_tac >> irule clientsEnv >> qexists_tac ‘netH (linkJ f g p r d)’ >>
 metis_tac [closedEnv_def,initial_related]
QED
val _=export_theory();
