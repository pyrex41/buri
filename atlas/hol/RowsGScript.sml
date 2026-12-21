open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open GatherITheory InvertTheory LexicalTheory SiteITheory AgendaFTheory ScopeETheory DriveETheory
 Work5Theory RulesETheory TotalETheory IssuedTheory pred_setTheory;
val _=new_theory "RowsG";
Definition zipG_def:
 (zipG Nil Nil = SOME ([]:(datum # datum # datum # datum) list)) ∧
 (zipG (Cell (Cell k (Cell v (Cell y Nil))) rs) (Cell c cs) =
   OPTION_MAP (CONS (k,v,y,c)) (zipG rs cs)) ∧
 (zipG r d = NONE)
End
Theorem zip_exactG:
 ∀rs. zipG (bodiesI rs) (proofsI rs) = SOME rs
Proof
 Induct >> simp [bodiesI_def,proofsI_def,enc_def,zipG_def] >>
 gen_tac >> PairCases_on ‘h’ >> fs [bodiesI_def,proofsI_def,enc_def,zipG_def,rowD_def]
QED
Definition signedG_def:
 signedG p (k,v,y,c) ⇔ ∃i ps vs e h.
 k = enc [Sym i;enc ps] ∧ ALOOKUP (defsE p) i = SOME (formalsE vs,e) ∧
 v = enc (prune ps (MAP Sym vs)) ∧ LENGTH vs = LENGTH ps ∧
 specLegalRow p (i,ps) h e ∧ deriveE F e (formalsE vs) (enc ps) (enc h) (enc [Sym i]) y c
End
Theorem signatureG:
 specWF p ∧ goodF p k h (v,y,c,xs) ⇒ signedG p (k,v,y,c)
Proof
 simp [goodF_def] >> strip_tac >>
 ‘tableI (defsE p) = p’ by (fs [specWF_def] >> simp [decodeE]) >>
 qpat_x_assum ‘specLegalRow _ _ _ _’ (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [specLegalRow_def] th)) >>
 ‘paramsE p i = formalsE vs’ by simp [paramsE_def] >>
 fs [] >> drule_all selectF >> simp [] >> strip_tac >>
 imp_res_tac Work5Theory.w_unique_call >> fs [item_def] >>
 simp [signedG_def] >> metis_tac []
QED
Theorem universal_rowsG:
 ∀p s r d. specWF p ∧ specOnline p s r d ⇒ ∃rs.
 zipG r d = SOME rs ∧ EVERY (signedG p) rs ∧ ALL_DISTINCT (MAP FST rs) ∧
 MEM (rootKey s) (MAP FST rs) ∧
 ∀k v y c. MEM (k,v,y,c) rs ⇒ ∃xs. scan F y xs ∧ set xs ⊆ set (MAP FST rs)
Proof
 rpt gen_tac >> strip_tac >> drule_all structural_graphF >>
 simp [specUniqueTargets_def,specEntry_def] >> strip_tac >>
 ‘rs' = tuplesF p out’ by
 (mp_tac (Q.SPEC ‘tuplesF p out’ zip_exactG) >> simp [tuplesF] >> metis_tac [zip_exactG,optionTheory.SOME_11]) >>
 qexists_tac ‘rs'’ >> simp [zip_exactG] >> gvs [tuplesF] >>
 mp_tac (Q.SPEC ‘tuplesF p out’ zip_exactG) >> simp [tuplesF] >> strip_tac >> simp [] >>
 conj_tac
 >- (simp [tuplesF_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> rpt gen_tac >> pairarg_tac >> simp [] >> metis_tac [signatureG])
 >> conj_tac >- (simp [MEM_MAP] >> metis_tac [pairTheory.FST]) >> metis_tac []
QED
Definition graphG_def:
 graphG src dst names r d l a t b ⇔ ∃rs i ps xs vs.
 zipG r d = SOME rs ∧ MEM (enc [Sym i;enc ps]) (MAP FST rs) ∧
 ALOOKUP src i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧
 ALOOKUP dst (names i ps) = SOME (prune ps xs,b) ∧ LIST_REL holds ps vs ∧
 l = ZIP (xs,vs) ∧ t = ZIP (prune ps xs,prune ps vs)
End
Theorem closure_iffG:
 zipG r d = SOME rowsG ⇒
 (closedF src dst (graphG src dst names r d) ⇔
  ∀i ps xs vs a b. MEM (enc [Sym i;enc ps]) (MAP FST rowsG) ∧
   ALOOKUP src i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧
   ALOOKUP dst (names i ps) = SOME (prune ps xs,b) ∧ LIST_REL holds ps vs ⇒
   certF src dst (graphG src dst names r d) (ZIP (xs,vs)) a
    (ZIP (prune ps xs,prune ps vs)) b)
Proof simp [closedF_def] >> strip_tac >> eq_tac >> rpt strip_tac
 >- (first_x_assum irule >> simp [graphG_def] >> metis_tac [])
 >> fs [graphG_def] >> gvs [] >> metis_tac []
QED
Theorem rootG:
 specWF p ∧ specOnline p s r d ∧ ALOOKUP src 2 = SOME ([u;v],a) ∧
 ALOOKUP dst (names 2 [quoteD s;Sym 9]) = SOME ([v],b) ⇒
 graphG src dst names r d [(u,s);(v,x)] a [(v,x)] b
Proof
 strip_tac >> drule_all universal_rowsG >> strip_tac >> simp [graphG_def] >>
 qexistsl_tac [‘2’,‘[quoteD s;Sym 9]’,‘[u;v]’,‘[s;x]’] >>
 fs [rootKey_def,quoteD_def,prune_def,staticD_def,enc_def,holds_any,REWRITE_RULE [quoteD_def] holds_literal]
QED
Theorem graph_replayG:
 specWF p ∧ specOnline p s r d ∧ ALOOKUP src 2 = SOME ([u;v],a) ∧
 ALOOKUP dst (names 2 [quoteD s;Sym 9]) = SOME ([v],b) ∧
 closedF src dst (graphG src dst names r d) ⇒
 ∀x ks out. replay src (λk. evalK src k [(u,s);(v,x)] a initial) ks out ⇔
 replay dst (λk. evalK dst k [(v,x)] b initial) ks out
Proof
 strip_tac >> gen_tac >> irule clientsF >>
 qexists_tac ‘graphG src dst names r d’ >> metis_tac [initial_related,closedF_def,rootG]
QED

open MixedFTheory GapGTheory ShapeWireTheory;
Theorem generated_gapG:
 names 2 [quoteD s;Sym 9] = 2 ⇒
 ¬closedF (srcG s) (slimS s) (graphG (srcG s) (slimS s) names (residualF s) traceG)
Proof
 strip_tac >> strip_tac >>
 ‘graphG (srcG s) (slimS s) names (residualF s) traceG [(113,s);(36,Nil)] (callG s) [(36,Nil)] (afterS s)’ by
 (irule rootG >> simp [srcG_def,slimS_def,ALOOKUP_def] >> metis_tac [folded_wfG,folded_onlineG]) >>
 mp_tac (Q.INST [‘s’|->‘s’,‘x’|->‘Nil’] folded_refutationG) >>
 metis_tac [closedF_def]
QED
val _=export_theory();

