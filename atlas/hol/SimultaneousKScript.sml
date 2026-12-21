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
open ContextHTheory ColumnsJTheory CoverageJTheory;
open LocalJTheory AutoEscapeTheory FreshJTheory;
open ProjectKTheory ScopeKTheory RejectKTheory RejectHTheory WitnessJTheory;
open BoundsKTheory ColumnsKTheory ContextualKTheory DriverKTheory CaptureJTheory LocalETheory;
open LowerKTheory;
val _=new_theory "SimultaneousK";
Theorem liveK:
 scopeJ xs ps vs l r (Lam site (SOME i) a) b ∧ MEM j xs ∧ MEM j (used (Lam site (SOME i) a)) ⇒
 captures (SOME i) a l ≠ []
Proof
 simp [scopeJ_def,visibleJ_def,used_def,MEM_FILTER] >> strip_tac >>
 drule_all bindingJ >> strip_tac >> fs [variableOKJ_def] >>
 ‘ALOOKUP (captures (SOME i) a l) j=ALOOKUP l j’ by (irule filtered_slot >> simp []) >>
 CCONTR_TAC >> fs [ALOOKUP_def] >> metis_tac [optionTheory.NOT_SOME_NONE]
QED
Theorem emptyK:
 used (Lam site (SOME i) a)=[] ⇒ captures (SOME i) a l=[]
Proof simp [captures_def,used_def] >> strip_tac >> simp []
QED
Theorem spine_shapesK:
 colsK t (enc [x;y]) (More a (More b (Lit Nil))) ⇒ shapeK t (enc [Sym 7;x;y]) (Prim ConsK (More a (More b (Lit Nil))))
Proof
 strip_tac >> mp_tac (Q.INST [‘t’|->‘t’,‘ys’|->‘[x;y]’,‘bs’|->‘[a;b]’] columnsK) >>
 simp [spine5_def] >> metis_tac [consK]
QED
Theorem route_readyK:
 alignCallK k h i qs ∧ LENGTH vals=LENGTH qs ∧ colsK t (enc vals) (spine5 bs) ∧
 P l t u (spine5 bs) ⇒
 routeK k h (Sym i) (enc vals) (edgeD (Sym i) qs vals why) P l t (Named i u)
    (Named (k.idsH i qs) (spine5 (prune qs bs)))
Proof
 simp [alignCallK_def,routeK_def] >> rpt strip_tac >>
 drule columnsK >> strip_tac >> metis_tac []
QED
val descend = simp [scopeJ_def,visibleJ_def,used_def] >> rpt strip_tac;
val opaque = irule opaqueK >> simp [];
Theorem simultaneousK:
 ∀xs ps m y a b P. lowerK k xs ps m y a b P ⇒
 ∀vs l t. scopeJ xs ps vs l t a b ⇒
 P l t a b ∧ (if m then colsK t y b else shapeK t y b)
Proof
 ho_match_mp_tac (Q.SPEC ‘k’ lowerK_ind) >> rpt conj_tac >| [
 simp [prove(“enc [Sym 8;z]=quoteD z”,simp [quoteD_def,enc_def]),literalK],
 (simp [] >> metis_tac [leafK]),
 (simp [colsK_def] >> metis_tac [enc_def,spine5_def,LIST_REL_NIL]),
 (descend >> metis_tac [cons_colsK]),
 (simp [enc_def] >> rpt strip_tac >> TRY (opaque >> NO_TAC) >> fs [scopeJ_def,visibleJ_def,used_def] >> metis_tac []),
 (rpt gen_tac >> Cases_on ‘pick’ >> descend >> metis_tac []),
 (simp [enc_def] >> rpt strip_tac >> TRY (opaque >> NO_TAC) >> fs [scopeJ_def,visibleJ_def,used_def] >> metis_tac []),
 (simp [enc_def] >> rpt strip_tac >> TRY (opaque >> NO_TAC) >> metis_tac [shared_bodyJ,emptyK]),
 (simp [enc_def] >> rpt strip_tac >> TRY (opaque >> NO_TAC) >> metis_tac [fresh_bodyJ,liveK]),
 (simp [opH_def,literalK] >> metis_tac [probe_pureE,coversE_def]),
 (simp [] >> rpt strip_tac >> drule_all op_shapeK >> strip_tac >> simp [] >>
 drule_all op_scopeK >> strip_tac >> res_tac >> fs [opH_def,opwireK_def] >> metis_tac []),
 (simp [] >> rpt strip_tac >> ‘scopeJ xs ps vs l t a' (More a (More b (Lit Nil)))’ by (fs [scopeJ_def,visibleJ_def,used_def] >> metis_tac []) >>
 res_tac >> TRY (metis_tac [spine_shapesK] >> NO_TAC) >> simp [opH_def,enc_def,quoteD_def] >> metis_tac []),
 (simp [] >> rpt strip_tac >> TRY (simp [edgeD_def,enc_def] >> opaque >> NO_TAC) >>
 ‘scopeJ xs ps vs l t a (spine5 bs)’ by (fs [scopeJ_def,visibleJ_def,used_def] >> metis_tac []) >>
 res_tac >> metis_tac [route_readyK])]
QED
Definition alignedK_def:
 alignedK k ((key,v,y,c),P) ⇔ ∀i ps xs a b.
 key=enc [Sym i;enc ps] ∧ ALOOKUP k.srcH i=SOME (xs,a) ∧ LENGTH xs=LENGTH ps ∧
 ALOOKUP k.dstH (k.idsH i ps)=SOME (prune ps xs,b) ⇒ lowerK k xs ps F y a b P
End
Theorem dischargeK:
 EVERY (alignedK k) checks ⇒ EVERY (localK k) checks
Proof
 simp [EVERY_MEM] >> rpt strip_tac >> PairCases_on ‘e’ >> res_tac >>
 fs [alignedK_def,localK_def] >> rpt strip_tac >> res_tac >> drule simultaneousK >>
 simp [] >> metis_tac [root_scopeJ]
QED
Theorem graphK:
 zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedK k p) checks ∧
 EVERY (alignedK k) checks ⇒ closedBound k.srcH k.dstH (netH k)
Proof metis_tac [dischargeK,DriverKTheory.closeK]
QED
val _=export_theory();
