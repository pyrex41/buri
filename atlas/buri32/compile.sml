val rowCode=Define ‘guardB n p keys k h a =
 bothB (EBool (sc_key p k)) (bothB (EBool (sc_history p (enc h)))
 (bothB (ansB a (item k (fieldsV a) (fieldsY a) (fieldsC a)))
 (depB (exec_edges n (fieldsY a)) keys)))’;
val guardOK=prove(
 “denB (guardB n p keys k h a) (validB n p keys k h a)”,
 simp [rowCode,valid] >> irule denAnd >> simp [denBool] >>
 irule denAnd >> simp [denBool] >> irule denAnd >> simp [ansOK,depOK]);
val code=Define ‘
 (loopB n p root keys [] seen = seen) ∧
 (loopB n p root keys ((k,h)::ws) seen =
 bothB (guardB n p keys k h (fetchB n p k h))
 (loopB n p root keys ws (eitherB seen (bothB (eqB k root) (eqB (enc h) Nil)))))’;
val loopOK=prove(
 “∀ws e b. denB e b ⇒ denB (loopB n p root keys ws e) (okB n p root keys ws b)”,
 Induct >> simp [code,rowsOK] >> gen_tac >> PairCases_on ‘h’ >>
 simp [code,rowsOK] >> rpt strip_tac >> irule denAnd >> simp [guardOK] >>
 first_x_assum irule >> irule denOr >> simp [] >> irule denAnd >> simp [denEq]);
val gate=Define ‘gateB n p s ws =
 bothB (uniqB (MAP FST ws)) (loopB n p (rootKey s) (enc (MAP FST ws)) ws (EBool F))’;
val gateOK=prove(
 “denB (gateB n p s ws) (ALL_DISTINCT (MAP FST ws) ∧
 okB n p (rootKey s) (enc (MAP FST ws)) ws F)”,
 simp [gate] >> irule denAnd >> simp [denUniq] >> irule loopOK >> simp [denBool]);
val program=Define ‘checkerB n p s ws =
 bothB (gateB n p s ws)
 (bothB (ECall [1] [EVar [2];litB (rawB n p ws)])
        (ECall [1] [EVar [3];litB (proofB n p ws)]))’;
val inputs=Define ‘inputsB r d=[([2:num],wireB r);([3],wireB d)]’;
val compareInputs=prove(
 “abiB P st ⇒ goesB P st (inputsB r d) (ECall [1] [EVar [2];litB x]) (VBool (r=x)) ∧
 goesB P st (inputsB r d) (ECall [1] [EVar [3];litB x]) (VBool (d=x))”,
 strip_tac >> conj_tac >> irule equalB >> simp [litOK] >>
 irule varOK >> simp [inputs,lookup_def,text_eqb_def]);
val bothOK=prove(
 “abiB P st ∧ goesB P st env e (VBool a) ∧ goesB P st env f (VBool b) ⇒
 goesB P st env (bothB e f) (VBool (a ∧ b))”,
 simp [both] >> metis_tac [boolOK,SIMP_RULE (srw_ss()) [] (Q.INST [‘z’|->‘F’] ifB)]);
val reduces=prove(
 “exec_verify n p s r d (tasks ws) ⇔
 (ALL_DISTINCT (MAP FST ws) ∧ okB n p (rootKey s) (enc (MAP FST ws)) ws F) ∧
 (r=rawB n p ws ∧ d=proofB n p ws)”,
 simp [exec_verify_def,heads,rowsBridge,distinct_equivalence,rootKey_def,enc_def] >> metis_tac []);
val machine=prove(
 “∀P st n p s ws r d. abiB P st ⇒
 goesB P st (inputsB r d) (checkerB n p s ws)
 (VBool (exec_verify n p s r d (tasks ws)))”,
 rpt strip_tac >> PURE_REWRITE_TAC [reduces,program] >>
 irule bothOK >> simp [] >> conj_tac
 >- metis_tac [denotes,gateOK] >>
 irule bothOK >> metis_tac [compareInputs]);
val start=Define ‘startB st n p s ws r d =
 <|ctl:=Eval (inputsB r d) (checkerB n p s ws);kont:=[];mem:=st|>’;
val operational=prove(
 “∀P st n p s ws r d. abiB P st ⇒
 ∃b. ∀fuel. runB P fuel (startB st n p s ws r d) =
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (exec_verify n p s r d (tasks ws))))”,
 simp [start,GSYM completed] >> metis_tac [doneEval,machine,completed]);
