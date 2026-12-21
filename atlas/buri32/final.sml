val storeB=Define ‘storeB = <|heap:=[];gvals:=[];gfuns:=[([0],FPrim PCons);([1],FPrim PEqual)]|>’;
val usable=prove(
 “∀P. abiB (P with stack_limit := NONE) storeB”,
 simp [abi,storeB,lookup_def,text_eqb_def]);
val ready=Define ‘preparedB n p ws ⇔ EVERY (λ(k,h).
 (∃v. fetchB n p k h=Specialize$ret v) ∧
 (∃res. exec_edges n (fieldsY (fetchB n p k h))=Specialize$ret res)) ws’;
val goodDeps=prove(
 “(case a of ([],OK v) => sc_cover v keys | _ => F) ⇒
 ∃res. a=Specialize$ret res”,
 Cases_on ‘a’ >> Cases_on ‘q’ >> Cases_on ‘r’ >> simp [SpecializeTheory.ret_def]);
val prepared=prove(
 “∀ws seen. okB n p root keys ws seen ⇒ preparedB n p ws”,
 Induct >> simp [ready] >> gen_tac >> PairCases_on ‘h’ >>
 simp [rowsOK,valid] >> fs [ready] >> metis_tac [goodDeps]);
val trueB=Define ‘acceptB P st fuel n p s ws r d ⇔
 runB P fuel (startB st n p s ws r d) = VDone [] (Normal (VBool T))’;
val exactB=prove(
 “∀P st n p s ws r d. abiB P st ⇒
 (exec_verify n p s r d (tasks ws) ⇔ ∃fuel. acceptB P st fuel n p s ws r d)”,
 rpt strip_tac >> drule operational >>
 disch_then (qspecl_then [‘n’,‘p’,‘s’,‘ws’,‘r’,‘d’] strip_assume_tac) >>
 simp [trueB] >> eq_tac >> strip_tac >- (qexists_tac ‘b’ >> simp []) >>
 pop_assum mp_tac >> rw []);
val noFail=prove(
 “∀P st fuel n p s ws r d. abiB P st ∧ acceptB P st fuel n p s ws r d ⇒ preparedB n p ws”,
 metis_tac [exactB,reduces,prepared]);
val witness=prove(
 “∀P st p s ws r d. abiB P st ∧ specWF p ⇒
 (verify32 p s r d ws ⇔ ∃n fuel. acceptB P st fuel n p s ws r d)”,
 metis_tac [verify_equivalence,finite_sound,eventual_acceptance,exactB,LESS_EQ_REFL]);
val equivalent=prove(
 “∀P st p s r d. abiB P st ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃ws n fuel. acceptB P st fuel n p s ws r d)”,
 metis_tac [witness,verifier_equivalence,allocationWF_def]);
val sealed=prove(
 “∀P st p s r d ws n fuel. abiB P st ∧ allocationWF p ∧
 acceptB P st fuel n p s ws r d ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 metis_tac [exactB,execution_closedBound]);
val enough=prove(
 “∀P st p s ws r d. abiB P st ∧ specWF p ∧ verify32 p s r d ws ⇒
 ∃bound. ∀n. bound≤n ⇒ preparedB n p ws ∧
 ∃b. ∀fuel. b≤fuel ⇒ acceptB P st fuel n p s ws r d”,
 rpt strip_tac >> ‘sc_verify p s r d (tasks ws)’ by metis_tac [verify_equivalence] >>
 drule eventual_acceptance >> strip_tac >> qexists_tac ‘b’ >> rpt strip_tac
 >- metis_tac [reduces,prepared] >>
 drule operational >>
 disch_then (qspecl_then [‘n’,‘p’,‘s’,‘ws’,‘r’,‘d’] strip_assume_tac) >>
 qexists_tac ‘b'’ >> rw [trueB] >> fs []);
val onlineB=prove(
 “∀P st p s r d. abiB P st ∧ allocationWF p ∧ specOnline p s r d ⇒
 ∃hist ws. walk32 r [(rootKey s,[])] [] hist ∧
 MAP (λ(k,v,y). (k,ALOOKUP hist k)) (MAP splitJ (argsK r)) =
 MAP (λ(k,h). (k,SOME h)) ws ∧
 ∃bound. ∀n. bound≤n ⇒ preparedB n p ws ∧
 ∃b. ∀fuel. b≤fuel ⇒ acceptB P st fuel n p s ws r d”,
 rpt strip_tac >> drule_all automatic_complete >> simp [auto32_def] >>
 strip_tac >> qexistsl_tac [‘hist’,‘ws’] >> simp [] >> metis_tac [enough,allocationWF_def]);
