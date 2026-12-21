val unOne=Define ‘
 (oneTapeB (Cell k (Cell h Nil)) = (k,argsK h)) ∧
 (oneTapeB _ = (Nil,[]))’;
val unTape=Define ‘readTapeB w = MAP oneTapeB (argsK w)’;
val decode=prove(
 “∀ws. readTapeB (tasks ws)=ws”,
 Induct >> simp [unTape,tasks_def,argsK_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [unTape,tasks_def,argsK_def,unOne,unpack5]);
val body=Define ‘bodyB n p s w =
 bothB (eqB w (tasks (readTapeB w))) (checkerB n p s (readTapeB w))’;
val rawVerdict=prove(
 “∀n p s r d w. specWF p ⇒
 (exec_verify n p s r d w ⇔
 w=tasks (readTapeB w) ∧ exec_verify n p s r d (tasks (readTapeB w)))”,
 rpt gen_tac >> strip_tac >> eq_tac >> strip_tac
 >- (‘∃ws. w=tasks ws’ by metis_tac [finite_sound,raw_verify_equivalence] >>
 gvs [decode]) >> metis_tac []);
val bodyOK=prove(
 “∀P st n p s w r d. abiB P st ∧ specWF p ⇒
 goesB P st (inputsB r d) (bodyB n p s w)
 (VBool (exec_verify n p s r d w))”,
 rpt strip_tac >> drule rawVerdict >>
 disch_then (qspecl_then [‘n’,‘s’,‘r’,‘d’,‘w’] (fn th=>PURE_ONCE_REWRITE_TAC [th])) >>
 simp [body] >> irule bothOK >> metis_tac [machine,denEq,denotes]);
val rawStart=Define ‘entryB st n p s w r d =
 <|ctl:=Eval (inputsB r d) (bodyB n p s w);kont:=[];mem:=st|>’;
val rawRun=prove(
 “∀P st n p s w r d. abiB P st ∧ specWF p ⇒
 ∃b. ∀fuel. runB P fuel (entryB st n p s w r d) =
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (exec_verify n p s r d w)))”,
 simp [rawStart,GSYM completed] >> metis_tac [doneEval,bodyOK,completed]);
val rawExact=prove(
 “∀P st n p s r d w. abiB P st ∧ specWF p ⇒
 (exec_verify n p s r d w ⇔
 ∃fuel. runB P fuel (entryB st n p s w r d)=VDone [] (Normal (VBool T)))”,
 rpt strip_tac >> drule_all rawRun >>
 disch_then (qspecl_then [‘n’,‘s’,‘w’,‘r’,‘d’] strip_assume_tac) >>
 simp [] >> eq_tac >> strip_tac >- (qexists_tac ‘b’ >> simp []) >>
 pop_assum mp_tac >> rw []);
val rawSpec=prove(
 “∀P st p s r d. abiB P st ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃w n fuel.
 runB P fuel (entryB st n p s w r d)=VDone [] (Normal (VBool T)))”,
 metis_tac [rawExact,execution_specCheck,allocationWF_def]);
val rawSeal=prove(
 “∀P st p s r d w n fuel. abiB P st ∧ allocationWF p ∧
 runB P fuel (entryB st n p s w r d)=VDone [] (Normal (VBool T)) ⇒
 preparedB n p (readTapeB w) ∧ w=tasks (readTapeB w) ∧
 (let k=linkO p r d in closedBound k.srcH k.dstH (netH k))”,
 rpt gen_tac >> strip_tac >>
 ‘specWF p’ by fs [allocationWF_def] >>
 ‘exec_verify n p s r d w’ by metis_tac [rawExact] >>
 ‘w=tasks (readTapeB w) ∧ exec_verify n p s r d (tasks (readTapeB w))’ by metis_tac [rawVerdict] >>
 metis_tac [execution_closedBound,reduces,prepared]);
val direct=REWRITE_RULE [runB,rawStart] rawSpec;
val directBound=REWRITE_RULE [runB,rawStart] rawSeal;
