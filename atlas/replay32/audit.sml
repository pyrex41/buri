open AtlasKLReplayTheory;
val _=let
 fun ensure b s=if b then () else raise Fail s
 fun inspect name = let val th=DB.fetch "AtlasKLReplay" name in
   ensure (null (hyp th) andalso null (free_vars (concl th)) andalso
   (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 val _=app (fn thy=>ensure (null (DB.axioms thy)) thy)
   ["buriObservation","buriKLSyntax","buriKLValue","buriKLParse","buriKLPrimitives",
    "buriKLControl","buriKLMetatheory","AtlasBuri","AtlasKLReplay"]
 fun exact (name,t)=ensure (aconv (concl (inspect name)) t) name
 val _=app exact [
 ("replay_specCheck", “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
  (specCheck p s r d ⇔ ∃w fuel.
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputsB r d) (rawR p s w);kont:=[];mem:=runtimeR (readTapeB w)|> () =
      VDone [] (Normal (VBool T)))”),
 ("fuel_threshold", “∀P p s w r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 ∃b. ∀fuel. runB P fuel (initialR p s w r d)=
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (sc_verify p s r d w)))”),
 ("decode_online", “parseR driverBytesR=SOME specSelf”),
 ("source_specCheck", “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃w st fuel.
 launchR driverBytesR (readTapeB w)=SOME st ∧
 runB P fuel <|ctl:=Eval (inputsB r d) (rawR p s w);kont:=[];mem:=st|> =
 VDone [] (Normal (VBool T)))”)]
 val f=TextIO.openIn "native.online"
 val _=ensure (aconv (stringSyntax.fromMLstring (TextIO.inputAll f before TextIO.closeIn f)
              ) (rhs(concl driverBytesR_def))) "native.online bytes"
 val f=TextIO.openIn "checker.kl"
 val _=ensure (aconv (stringSyntax.fromMLstring (TextIO.inputAll f before TextIO.closeIn f))
              (rhs(concl checkerBytesN_def))) "checker.kl bytes"
 fun report name=(print ("BEGIN "^name^"\n");print_thm (inspect name);print ("\nPASS "^name^"\n"))
 val _=app report ["fragment_simulation","driver_supported","lookup_compiled","selector_execution",
 "collector_execution","coverage_execution","rows_execution","admission_equivalence","tape_equivalence",
 "verifier_execution","raw_execution_replay","fuel_threshold","witness_acceptance","replay_specCheck",
 "replay_closedBound","online_replay","decode_online","source_specCheck",
 "native_signatures","native_install","native_edges_body","curried_call","native_edges_execution"]
 in print "PASS AtlasKLReplay\n" end;
