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
val _=new_theory "GraphH";
Definition issuedH_def:
 issuedH k p ((key,v,y,c),P) ⇔ ∃i ps vs e h.
 key=enc [Sym i;enc ps] ∧ ALOOKUP (defsE p) i=SOME (formalsE vs,e) ∧
 v=enc (prune ps (MAP Sym vs)) ∧ LENGTH vs=LENGTH ps ∧ specLegalRow p (i,ps) h e ∧
 proofH k F e (formalsE vs) (enc ps) (enc h) (enc [Sym i]) y c P
End
Definition localH_def:
 localH k ((key,v,y,c),P) ⇔ ∀i ps xs vs a b.
 key=enc [Sym i;enc ps] ∧ ALOOKUP k.srcH i=SOME (xs,a) ∧ LENGTH xs=LENGTH ps ∧
 ALOOKUP k.dstH (k.idsH i ps)=SOME (prune ps xs,b) ∧ LIST_REL holds ps vs ⇒
 P (ZIP (xs,vs)) (ZIP (prune ps xs,prune ps vs)) a b
End
Theorem buildH:
 ∀rows. EVERY (signedG p) rows ⇒ ∃checks. MAP FST checks=rows ∧ EVERY (issuedH k p) checks
Proof
 Induct >> simp [] >>
 gen_tac >> PairCases_on ‘h’ >> simp [signedG_def] >> rpt strip_tac >>
 res_tac >> drule (Q.INST [‘k’|->‘k’] synthH) >> disch_then (qspec_then ‘k’ strip_assume_tac) >>
 qexists_tac ‘((h0,h1,h2,h3),pred)::checks’ >> simp [issuedH_def] >> metis_tac []
QED
Theorem closeH:
 zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedH k p) checks ∧
 EVERY (localH k) checks ⇒ closedPlus k.srcH k.dstH (netH k)
Proof
 simp [closedPlus_def,EVERY_MEM] >> rpt strip_tac >>
 qpat_x_assum ‘netH _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [netH_def,graphG_def]) >>
 gvs [MEM_MAP] >> PairCases_on ‘y'’ >> gvs [] >>
 res_tac >> fs [issuedH_def,localH_def] >>
 drule inductH >> simp [termH_def] >> metis_tac []
QED
Theorem driverH:
 ∀k p s. specWF p ∧ specOnline p s k.rawH k.whyH ⇒
 specUniqueTargets k.rawH k.whyH ∧ specSitesResolved p k.rawH k.whyH ∧ specEntry p s k.rawH k.whyH ∧
 ∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedH k p) checks ∧
 (EVERY (localH k) checks ⇒ closedPlus k.srcH k.dstH (netH k))
Proof
 rpt gen_tac >> strip_tac >> drule_all structural_graphF >> simp [] >> strip_tac >>
 drule_all universal_rowsG >> strip_tac >> drule (Q.INST [‘k’|->‘k’] buildH) >> disch_then (qspec_then ‘k’ mp_tac) >>
 strip_tac >> qexists_tac ‘checks’ >> simp [] >> metis_tac [closeH]
QED
Definition exampleH_def:
 exampleH s = <|srcH:=leftH s; dstH:=rightH s; idsH:=(λi ps. i); rawH:=outH s; whyH:=traceH|>
End
Theorem unmetH:
 ∀s. (∃checks. zipG (outH s) traceH=SOME (MAP FST checks) ∧ EVERY (issuedH (exampleH s) (inputH s)) checks) ∧
 (∀checks. zipG (outH s) traceH=SOME (MAP FST checks) ∧ EVERY (issuedH (exampleH s) (inputH s)) checks ⇒
 ∃item. MEM item checks ∧ ¬localH (exampleH s) item)
Proof
 gen_tac >> mp_tac (Q.SPECL [‘exampleH s’,‘inputH s’,‘s’] driverH) >>
 ‘(exampleH s).rawH = outH s ∧ (exampleH s).whyH = traceH’ by simp [exampleH_def] >>
 simp [onlineH,wfH] >> strip_tac >> conj_tac >- metis_tac [] >>
 rpt strip_tac >> CCONTR_TAC >>
 ‘EVERY (localH (exampleH s)) checks'’ by metis_tac [EVERY_MEM] >>
 ‘closedPlus (exampleH s).srcH (exampleH s).dstH (netH (exampleH s))’ by metis_tac [closeH] >>
 mp_tac (Q.SPEC ‘s’ blockedH) >> fs [netH_def,exampleH_def,generatedH_def]
QED
val _=export_theory();
