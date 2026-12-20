open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory pairTheory buriNativeTheory buriObservationTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory
     buriKLMetatheoryTheory buriKLambdaEvaluatorPrimitivesTheory
     buriKLambdaEvaluatorEquationsTheory buriKLambdaEvaluatorCaptureTheory
     buriKLambdaEvaluatorRefinementTheory;
val _ = new_theory "buriKLambdaEvaluatorSamples";
val _ = numLib.prefer_num();
Definition run_eval_def:
 run_eval e (z:int) =
   buriNative$run 400 buriKLambdaEvaluatorCapture$program "kl:buri.eval"
   [buriNative$Nil; buriKLambdaEvaluatorCapture$enc_term e; buriKLambdaEvaluatorCapture$enc_env [];
     buriNative$Integer z]
End

Definition p_let_def:
 p_let =
   buriKLambdaEvaluatorCapture$TLet "x" (buriKLambdaEvaluatorCapture$TLit
     (buriKLambdaEvaluatorCapture$RInt 1)) (buriKLambdaEvaluatorCapture$TPrim "+"
     [buriKLambdaEvaluatorCapture$TVar "x"; buriKLambdaEvaluatorCapture$TLit
     (buriKLambdaEvaluatorCapture$RInt 2)])
End

Definition p_trap_def:
 p_trap =
   buriKLambdaEvaluatorCapture$TTrap (buriKLambdaEvaluatorCapture$TRaise
     (buriKLambdaEvaluatorCapture$TLit (buriKLambdaEvaluatorCapture$RStr "boom")))
     (buriKLambdaEvaluatorCapture$TLambda "m" (buriKLambdaEvaluatorCapture$TVar "m"))
End

Definition p_nonbool_def:
 p_nonbool =
   buriKLambdaEvaluatorCapture$TIf (buriKLambdaEvaluatorCapture$TLit
     (buriKLambdaEvaluatorCapture$RInt 1)) (buriKLambdaEvaluatorCapture$TLit
     (buriKLambdaEvaluatorCapture$RInt 2)) (buriKLambdaEvaluatorCapture$TLit
     (buriKLambdaEvaluatorCapture$RInt 3))
End

Definition p_app_def:
 p_app =
   buriKLambdaEvaluatorCapture$TApply (buriKLambdaEvaluatorCapture$TLambda "f"
     (buriKLambdaEvaluatorCapture$TApply (buriKLambdaEvaluatorCapture$TVar "f")
     (buriKLambdaEvaluatorCapture$TLit (buriKLambdaEvaluatorCapture$RInt 4))))
   (buriKLambdaEvaluatorCapture$TLambda "y" (buriKLambdaEvaluatorCapture$TPrim "*"
     [buriKLambdaEvaluatorCapture$TVar "y"; buriKLambdaEvaluatorCapture$TVar "y"]))
End

Definition p_closure_eq_def:
 p_closure_eq =
   buriKLambdaEvaluatorCapture$TPrim "=" [buriKLambdaEvaluatorCapture$TLambda "x"
     (buriKLambdaEvaluatorCapture$TVar "x"); buriKLambdaEvaluatorCapture$TLambda "x"
     (buriKLambdaEvaluatorCapture$TVar "x")]
End

Definition p_closure_data_eq_def:
 p_closure_data_eq =
   buriKLambdaEvaluatorCapture$TPrim "=" [buriKLambdaEvaluatorCapture$TLambda "x"
     (buriKLambdaEvaluatorCapture$TVar "x"); buriKLambdaEvaluatorCapture$TLit
     (buriKLambdaEvaluatorCapture$RInt 1)]
End

val goals = [
("sample_let", ``run_eval p_let (20:int) =
   buriNative$Returned (enc_verdict (WRet (RInt (3:int))))``),
 ("sample_trap", ``run_eval p_trap (20:int) =
   buriNative$Returned (enc_verdict (WRet (RStr "boom")))``),
 ("sample_nonbool", ``run_eval p_nonbool (20:int) =
   buriNative$Returned (enc_verdict (WRaise "nonboolean-condition"))``),
 ("sample_app", ``run_eval p_app (20:int) =
   buriNative$Returned (enc_verdict (WRet (RInt (16:int))))``),
("sample_budget", ``run_eval p_app (2:int) =
    buriNative$Returned (enc_verdict WBudget)``),
 ("sample_closure_eq", ``run_eval p_closure_eq (20:int) =
    buriNative$Returned (enc_verdict WUnsupported)``),
 ("sample_closure_data_eq", ``run_eval p_closure_data_eq (20:int) =
    buriNative$Returned (enc_verdict (WRet (RBool F)))``),
 ("samples_in_profile", ``buriKLambdaEvaluatorRefinement$sub p_let /\
    buriKLambdaEvaluatorRefinement$sub p_trap /\
    buriKLambdaEvaluatorRefinement$sub p_nonbool /\
    buriKLambdaEvaluatorRefinement$sub p_app /\
    buriKLambdaEvaluatorRefinement$sub p_closure_eq``),
("sample_let_machine", ``!P s. pure P ==> prims s ==>
   ?m. krun P m <|ctl := Eval [] (tr p_let); kont := []; mem := s|> () =
       VDone [] (Normal (VNum (NInt 3)))``),
 ("sample_let_kl", ``
   krun pure_profile 40 <|ctl := Eval [] (tr p_let); kont := []; mem := prim_store|> () =
   VDone [] (Normal (VNum (NInt 3)))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorSamples.KLambdaEvaluatorSamples." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorSamples.KLambdaEvaluatorSamples." goals;
val _ = export_theory();
