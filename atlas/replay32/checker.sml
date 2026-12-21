val admissible=Define ‘admitR p s ws ⇔
 sc_distinct (enc (MAP FST ws)) ∧ MEM (rootKey s,[]) ws ∧
 EVERY (λ(k,h). sc_key p k ∧ sc_history p (enc h)) ws’;
val admission=prove(
 “specWF p ⇒ (admitR p s ws ⇔ ALL_DISTINCT (MAP FST ws) ∧ MEM (rootKey s,[]) ws ∧
 EVERY (λz. z ∈ domainF p) ws)”,
 strip_tac >> drule source_key_equivalence >> drule history_equivalence >>
 drule sigCorrect >> rpt strip_tac >>
 simp [admissible,distinct_equivalence,EVERY_MEM,pairTheory.FORALL_PROD,domainF_def,keysCorrect,EVERY_MEM]);
val machineR=Define ‘runtimeR ws=installR (MAP FST ws) (srcJ sourceO specSelf)’;
val termR=Define ‘checkR p s ws =
 if admitR p s ws then
 bothB (auditR p ws)
 (bothB (ECall [1] [EVar [2];expectR p rowR ws])
        (ECall [1] [EVar [3];expectR p proofR ws]))
 else EBool F’;
val goalR=prove(
 “allocationWF p ⇒ (verify32 p s r d ws ⇔ admitR p s ws ∧
 closedR p (MAP FST ws) ws ∧ r=recordsD (formF p) (bodyF p) ws ∧ d=certs5 (proofF p) ws)”,
 strip_tac >> drule verifier_exact >> ‘specWF p’ by fs [allocationWF_def] >>
 drule admission >> simp [tape32_def,closed32_def,closure] >> metis_tac []);
val verifyR=prove(
 “∀P p s ws r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 goesB P (runtimeR ws) (inputsB r d) (checkR p s ws) (VBool (verify32 p s r d ws))”,
 rpt strip_tac >> drule goalR >> disch_then (fn t=>PURE_REWRITE_TAC [t]) >>
 Cases_on ‘admitR p s ws’ >> simp [termR,yesR,machineR] >>
 ‘specWF p’ by fs [allocationWF_def] >>
 ‘EVERY (λz. z ∈ domainF p) ws’ by metis_tac [admission] >>
 ‘readyR P (installR (MAP FST ws) (srcJ sourceO specSelf))’ by metis_tac [installed] >>
 mp_tac (Q.INST [‘ks’|->‘MAP FST (ws:(datum # datum list) list)’,‘rho’|->‘inputsB r d’] generated) >>
 simp [] >> disch_then (qspec_then ‘ws’ mp_tac) >> simp [] >> strip_tac >>
 irule bothR >> simp [] >> irule bothR >> simp [] >>
 conj_tac >> irule equalB >> simp [abiR] >>
 irule varOK >> simp [inputsB_def,lookup_def,text_eqb_def]);
val bodyRaw=Define ‘rawR p s w =
 if w=tasks (readTapeB w) then checkR p s (readTapeB w) else EBool F’;
val fullR=prove(
 “∀P p s w r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 goesB P (runtimeR (readTapeB w)) (inputsB r d) (rawR p s w)
 (VBool (sc_verify p s r d w))”,
 rpt strip_tac >> ‘specWF p’ by fs [allocationWF_def] >>
 Cases_on ‘w=tasks (readTapeB w)’ >> simp [bodyRaw]
 >- (‘sc_verify p s r d w ⇔ verify32 p s r d (readTapeB w)’ by metis_tac [verify_equivalence] >>
 simp [verifyR]) >>
 ‘¬sc_verify p s r d w’ by metis_tac [wire_inversion,raw_verify_equivalence,tape_roundtrip] >>
 simp [yesR]);
val beginR=Define ‘initialR p s w r d =
 <|ctl:=Eval (inputsB r d) (rawR p s w);kont:=[];mem:=runtimeR (readTapeB w)|>’;
val runProof=prove(
 “∀P p s w r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 ∃b. ∀fuel. runB P fuel (initialR p s w r d)=
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (sc_verify p s r d w)))”,
 rpt strip_tac >> PURE_REWRITE_TAC [beginR,GSYM doneB_def] >>
 irule silent_path_run >>
 qexists_tac ‘<|ctl:=Ret (VBool (sc_verify p s r d w));kont:=[];mem:=runtimeR (readTapeB w)|>’ >>
 conj_tac >- (simp [doneB_def] >> qexists_tac ‘0’ >> simp [runB_def,Once buriKLMetatheoryTheory.run_def,next_def]) >> metis_tac [fullR,goes]);
val iffR=prove(
 “∀P p s w r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (sc_verify p s r d w ⇔ ∃fuel. runB P fuel (initialR p s w r d)=VDone [] (Normal (VBool T)))”,
 rpt strip_tac >> drule_all runProof >>
 disch_then (qspecl_then [‘s’,‘w’,‘r’,‘d’] strip_assume_tac) >>
 simp [] >> eq_tac >> strip_tac >- (qexists_tac ‘b’ >> simp []) >>
 pop_assum mp_tac >> rw []);
val exactR=prove(
 “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃w fuel. runB P fuel (initialR p s w r d)=VDone [] (Normal (VBool T)))”,
 metis_tac [iffR,spec_equivalence]);
val sealR=prove(
 “∀P p s w r d fuel. P.stack_limit=NONE ∧ allocationWF p ∧
 runB P fuel (initialR p s w r d)=VDone [] (Normal (VBool T)) ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 metis_tac [exactR,check_implies_closedBound]);
val rawExact=REWRITE_RULE [runB_def,beginR] exactR;
val autoR=prove(
 “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ∧ specOnline p s r d ⇒
 ∃hist ws. walk32 r [(rootKey s,[])] [] hist ∧
 MAP (λ(k,v,y). (k,ALOOKUP hist k)) (MAP splitJ (argsK r)) =
 MAP (λ(k,h). (k,SOME h)) ws ∧
 ∃fuel. runB P fuel (initialR p s (tasks ws) r d)=VDone [] (Normal (VBool T))”,
 rpt strip_tac >> drule_all automatic_complete >> simp [auto32_def] >>
 strip_tac >> qexistsl_tac [‘hist’,‘ws’] >> simp [] >>
 metis_tac [iffR,verify_equivalence,allocationWF_def]);
