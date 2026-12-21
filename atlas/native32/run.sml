val inputs=Define ‘inputU p s r d w=[([0:num],wireU p);([1],wireU s);([2],wireU r);([3],wireU d);([4],wireU w)]’;
val check=Define ‘invokeU=ECall (of_string "cc.verify") [EVar [0];EVar [1];EVar [2];EVar [3];EVar [4]]’;
val start=Define ‘startU p s r d w = <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=machineU|>’;
val execution=prove(
 “∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
 goesB P machineU (inputU p s r d w) invokeU (VBool (sc_verify p s r d w))”,
 ‘∀P p s r d w. specWF p ⇒ evU P (inputU p s r d w) invokeU (VBool (sc_verify p s r d w))’ by
 (rpt strip_tac >> simp [inputs,check,of_string_def] >> proveEv [flat verifyU] >> simp []) >>
 rpt strip_tac >> ‘freeU P=P’ by (simp [Once profile_component_equality,unlimited]) >> metis_tac [ev]);
val threshold=prove(
 “∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
 ∃b. ∀fuel. runB P fuel (startU p s r d w) =
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (sc_verify p s r d w)))”,
 rpt strip_tac >> PURE_REWRITE_TAC [start,GSYM doneB_def] >> irule silent_path_run >>
 qexists_tac ‘<|ctl:=Ret (VBool (sc_verify p s r d w));kont:=[];mem:=machineU|>’ >>
 conj_tac >- (simp [doneB_def] >> qexists_tac ‘0’ >> simp [runB_def,Once buriKLMetatheoryTheory.run_def,next_def]) >>
 metis_tac [execution,goes]);
val iffU=prove(
 “∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
 (sc_verify p s r d w ⇔ ∃fuel. runB P fuel (startU p s r d w)=VDone [] (Normal (VBool T)))”,
 rpt strip_tac >> drule_all threshold >>
 disch_then (qspecl_then [‘s’,‘r’,‘d’,‘w’] strip_assume_tac) >>
 simp [] >> eq_tac >> strip_tac >- (qexists_tac ‘b’ >> simp []) >> pop_assum mp_tac >> rw []);
val exactU=prove(
 “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃w fuel. runB P fuel (startU p s r d w)=VDone [] (Normal (VBool T)))”,
 metis_tac [iffU,spec_equivalence,allocationWF_def]);
val sealU=prove(
 “∀P p s r d w fuel. P.stack_limit=NONE ∧ allocationWF p ∧
 runB P fuel (startU p s r d w)=VDone [] (Normal (VBool T)) ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 metis_tac [exactU,check_implies_closedBound]);
val autoU=prove(
 “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ∧ specOnline p s r d ⇒
 ∃hist ws. walk32 r [(rootKey s,[])] [] hist ∧
 MAP (λ(k,v,y). (k,ALOOKUP hist k)) (MAP splitJ (argsK r)) =
 MAP (λ(k,h). (k,SOME h)) ws ∧
 ∃fuel. runB P fuel (startU p s r d (tasks ws))=VDone [] (Normal (VBool T))”,
 rpt strip_tac >> drule_all automatic_complete >> simp [auto32_def] >>
 strip_tac >> qexistsl_tac [‘hist’,‘ws’] >> simp [] >>
 metis_tac [iffU,verify_equivalence,allocationWF_def]);
val rawExact=REWRITE_RULE [start,check,runB_def] exactU;
