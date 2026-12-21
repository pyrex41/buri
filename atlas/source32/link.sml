open AtlasSourceTheory AtlasNativeTheory;
val _=new_theory "AtlasSourceLink";
(* Use the original parser and store from the execution development.
   Keep failed parsing as NONE throughout the installation interface. *)
Definition compiledDefs_def:
 compiledDefs src = OPTION_BIND (compileS (block src))
   (λbytes. OPTION_BIND (formsN bytes) parseDefsN)
End
Definition sourceStore_def:
 sourceStore src = OPTION_MAP
  (λds. storeB with gfuns:=builtinsR ++
       (libU ++ (MAP (λ(f,ps,b). (f,FUser ps b)) ds ++ tableU (srcJ sourceO specSelf))))
  (compiledDefs src)
End
Theorem checker_bytes:
 psFile=checkerBytesN
Proof
 PURE_REWRITE_TAC [psFile_def,checkerBytesN_def] >> REFL_TAC
QED
Theorem compiled_definitions:
 compiledDefs shenFile=checkerN
Proof
 simp [compiledDefs_def,checker_compilation,checker_bytes,checkerN_def]
QED
Theorem compiled_store:
 sourceStore shenFile=SOME machineU
Proof
 strip_assume_tac native_install >>
 simp [sourceStore_def,compiled_definitions,machineU_def,installU_def,defsU_def]
QED
Theorem source_execution:
 ∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
 ∃m b. sourceStore shenFile=SOME m ∧
 ∀fuel. runB P fuel <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=m|> =
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (sc_verify p s r d w)))
Proof
 simp [compiled_store] >> metis_tac [verify_threshold,startU_def]
QED
Theorem source_acceptance:
 ∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃m w fuel. sourceStore shenFile=SOME m ∧
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputU p s r d w) (ECall (of_string "cc.verify")
       [EVar [0];EVar [1];EVar [2];EVar [3];EVar [4]]);kont:=[];mem:=m|> () =
      VDone [] (Normal (VBool T)))
Proof
 simp [compiled_store] >> metis_tac [native_specCheck]
QED
val _=export_theory();
