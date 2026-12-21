val finiteRows=prove(
 “∀p root keys r d w seen. specWF p ∧ exec_rows n p root keys r d w seen ⇒
 sc_rows p root keys r d w seen”,
 inductionSh "sc_rows" >> simp [sc_rowsEq,exec_rowsEq,checkReturn] >>
 rpt strip_tac >> gvs [] >> metis_tac [REWRITE_RULE [item_def,enc_def] finiteSh]);
val eventualRows=prove(
 “∀p root keys r d w seen. sc_rows p root keys r d w seen ⇒
 ∃b. ∀n. b≤n ⇒ exec_rows n p root keys r d w seen”,
 inductionSh "sc_rows" >> simp [sc_rowsEq,exec_rowsEq,checkReturn,sc_edgesEq,exec_edgesEq] >>
 rpt strip_tac >> gvs [] >> res_tac >>
 fs [acalls_def,yields_def] >>
 qexists_tac ‘MAX b (MAX b' b'')’ >> simp [MAX_LE] >> metis_tac []);
val finiteSafe=prove(
 “∀n p s r d w. specWF p ∧ exec_verify n p s r d w ⇒ sc_verify p s r d w”,
 simp [exec_verifyEq,sc_verifyEq] >> metis_tac [finiteRows]);
val eventualSh=prove(
 “∀p s r d w. sc_verify p s r d w ⇒ ∃b. ∀n. b≤n ⇒ exec_verify n p s r d w”,
 simp [exec_verifyEq,sc_verifyEq] >> metis_tac [eventualRows]);
val convergenceSh=prove(
 “∀p s r d w. specWF p ⇒ ∃b. ∀n. b≤n ⇒
 (exec_verify n p s r d w ⇔ ∃ws. w=tasks ws ∧ verify32 p s r d ws)”,
 rpt strip_tac >> Cases_on ‘sc_verify p s r d w’ >- metis_tac [eventualSh,rawSh] >>
 qexists_tac ‘0’ >> metis_tac [finiteSafe,rawSh]);
val runtimeSh=prove(
 “∀p s r d. allocationWF p ⇒
 (specCheck p s r d ⇔ ∃w n. exec_verify n p s r d w)”,
 metis_tac [finiteSafe,eventualSh,exactSh,allocationWF_def,LESS_EQ_REFL]);
val runtimeSound=prove(
 “∀p s r d w n. allocationWF p ∧ exec_verify n p s r d w ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 metis_tac [finiteSafe,soundSh,allocationWF_def]);
val runtimeDriver=prove(
 “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒
 ∃w b. ∀n. b≤n ⇒ exec_verify n p s r d w”,
 metis_tac [fullSh,eventualSh]);
