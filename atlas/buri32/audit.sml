open AtlasBuriTheory;
val _=let
 fun ensure b s=if b then () else raise Fail s
 fun inspect name = let val th=DB.fetch "AtlasBuri" name in
   ensure (null (hyp th) andalso null (free_vars (concl th)) andalso
   (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 val _=app (fn thy=>ensure (null (DB.axioms thy)) thy)
   ["buriObservation","buriKLSyntax","buriKLValue","buriKLParse","buriKLPrimitives",
    "buriKLControl","buriKLMetatheory","AtlasBuri"]
 fun exact (name,t)=ensure (aconv (concl (inspect name)) t) name
 val _=app exact [
 ("buri_specCheck", “∀P st p s r d. abiB P st ∧ allocationWF p ⇒
  (specCheck p s r d ⇔ ∃w n fuel.
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputsB r d) (bodyB n p s w);kont:=[];mem:=st|> () =
      VDone [] (Normal (VBool T)))”),
 ("buri_closedBound", “∀P st p s r d w n fuel. abiB P st ∧ allocationWF p ∧
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputsB r d) (bodyB n p s w);kont:=[];mem:=st|> () =
      VDone [] (Normal (VBool T)) ⇒
    preparedB n p (readTapeB w) ∧ w=tasks (readTapeB w) ∧
    (let k=linkO p r d in closedBound k.srcH k.dstH (netH k))”),
 ("raw_execution", “∀P st n p s w r d. abiB P st ∧ specWF p ⇒
    ∃b. ∀fuel. runB P fuel (entryB st n p s w r d) =
      if fuel<b then VExhausted [] else VDone [] (Normal (VBool (exec_verify n p s r d w)))”),
 ("abi_inhabited", “∀P. abiB (P with stack_limit := NONE) storeB”)]
 fun report name=(print ("BEGIN "^name^"\n");print_thm (inspect name);print ("\nPASS "^name^"\n"))
 val _=app report ["tape_roundtrip","raw_verdict","raw_execution","buri_specCheck",
 "buri_closedBound","wire_equality","call_two","literal_correct","silent_path_run",
 "covers_targets","replay_inversion","loop_correct","checker_cek","checker_run",
 "abi_inhabited","fixed_clock","acceptance_prepared","witness_equivalence",
 "specCheck_equivalence","accepted_closedBound","sufficient_clocks","online_acceptance"]
 in print "PASS AtlasBuri\n" end;
