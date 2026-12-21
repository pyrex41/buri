open AtlasKLReplayTheory AtlasNativeTheory;
val _=let
 fun ensure b s=if b then () else raise Fail s
 fun inspect name = let val th=DB.fetch "AtlasNative" name in
   ensure (null (hyp th) andalso null (free_vars (concl th)) andalso
   (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 val _=app (fn thy=>ensure (null (DB.axioms thy)) thy)
   ["buriObservation","buriKLSyntax","buriKLValue","buriKLParse","buriKLPrimitives",
    "buriKLControl","buriKLMetatheory","AtlasBuri","AtlasKLReplay","AtlasNative"]
 fun exact (name,t)=ensure (aconv (concl (inspect name)) t) name
 val _=app exact [
 ("native_specCheck", “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
  (specCheck p s r d ⇔ ∃w fuel.
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputU p s r d w) (ECall (of_string "cc.verify")
       [EVar [0];EVar [1];EVar [2];EVar [3];EVar [4]]);kont:=[];mem:=machineU|> () =
      VDone [] (Normal (VBool T)))”),
 ("verify_threshold", “∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
 ∃b. ∀fuel. runB P fuel (startU p s r d w)=
 if fuel<b then VExhausted [] else VDone [] (Normal (VBool (sc_verify p s r d w)))”),
 ("native_closedBound", “∀P p s r d w fuel. P.stack_limit=NONE ∧ allocationWF p ∧
 runB P fuel (startU p s r d w)=VDone [] (Normal (VBool T)) ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”),
 ("native_verify", “∀P p s r d w. specWF p ⇒
 callU P (of_string "cc.verify") [wireU p;wireU s;wireU r;wireU d;wireU w] (VBool (sc_verify p s r d w))”)]
 val _=ensure (aconv (concl machineU_def) “machineU=installU 0 (srcJ sourceO specSelf)”) "fixed store"
 val _=ensure (aconv (concl defsU_def) “defsU=MAP (λ(f,ps,b). (f,FUser ps b)) (THE checkerN)”) "source"
 fun checkFile (path,th)=let val f=TextIO.openIn path in
    ensure (aconv (stringSyntax.fromMLstring (TextIO.inputAll f before TextIO.closeIn f))
               (rhs(concl th))) path end
 val _=app checkFile [("native.online",driverBytesR_def),("checker.kl",checkerBytesN_def)]
 fun report name=(print ("BEGIN "^name^"\n");print_thm (inspect name);print ("\nPASS "^name^"\n"))
 val _=app report ["symbol_injective","encoded_equality","driver_execution","driver_binding",
 "call_arguments","user_dispatch","pattern_execution","patterns_execution","key_execution",
 "history_execution","path_execution","coverage_execution","distinct_execution","fn_binding",
 "curried_adapter","native_selector","native_collector","rows_execution","map_execution",
 "member_execution","length_execution","not_execution","head_error","trap_error","bad_map_rejected",
 "native_verify","verify_execution","verify_threshold","verify_witness","native_specCheck",
 "native_closedBound","native_online"]
 in print "PASS AtlasNative\n" end;
