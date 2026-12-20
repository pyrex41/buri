open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory pairTheory buriNativeTheory buriObservationTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory
     buriKLMetatheoryTheory buriKLambdaEvaluatorPrimitivesTheory
     buriKLambdaEvaluatorEquationsTheory buriKLambdaEvaluatorCaptureTheory
     buriKLambdaEvaluatorGlobalTheory buriKLambdaEvaluatorRefinementTheory
     buriNativeCompositionTheory buriKLambdaEvaluatorForwardTheory buriKLambdaEvaluatorExtendedTheory;
val _ = new_theory "buriKLambdaEvaluatorComplete";
val _ = numLib.prefer_num();
Inductive tausn:
 (!P c. tausn P (0:num) c c) /\
 (!P n c c' c''. buriKLControl$next P c = buriKLControl$MTau c' /\
   tausn P n c' c'' ==> tausn P (SUC n) c c'')
End

Definition halts_def:
 halts P c n =
   (?c' out. tausn P n c c' /\ buriKLControl$next P c' = buriKLControl$MFinal out)
End

Definition decided_def:
 decided w = (case w of
    buriKLambdaEvaluatorCapture$WRet v => T
  | buriKLambdaEvaluatorCapture$WRaise m => T
  | _ => F)
End

Definition CE_def:
 CE ds P s n =
   (!e env k z. buriKLambdaEvaluatorExtended$sub2 e ==>
    buriKLambdaEvaluatorExtended$okenv2 ds env ==> (&n:int) < z ==>
    halts P <|ctl := buriKLControl$Eval (buriKLambdaEvaluatorRefinement$tr_env env)
                                      (buriKLambdaEvaluatorRefinement$tr e);
              kont := k; mem := s|> n ==>
    ?w F0. (!K. F0 <= K ==>
      buriKLambdaEvaluatorCapture$ask K "kl:buri.eval"
        [buriKLambdaEvaluatorGlobal$enc_defs ds; buriKLambdaEvaluatorCapture$enc_term e;
         buriKLambdaEvaluatorCapture$enc_env env; buriNative$Integer z] =
      SOME (buriKLambdaEvaluatorCapture$enc_verdict w)) /\
      buriKLambdaEvaluatorComplete$decided w /\ buriKLambdaEvaluatorExtended$okv ds w /\
      buriKLambdaEvaluatorExtended$ev P s e env w)
End

Definition CA_def:
 CA ds P s n =
   (!fv av k z c. buriKLambdaEvaluatorExtended$ok2 ds fv ==>
    buriKLambdaEvaluatorExtended$ok2 ds av ==> (&n:int) + 1 < z ==>
    buriKLControl$apply_value P (buriKLambdaEvaluatorRefinement$tr_rv fv)
      [buriKLambdaEvaluatorRefinement$tr_rv av] k s = buriKLControl$MTau c ==>
    halts P c n ==>
    ?w F0. (!K. F0 <= K ==>
      buriKLambdaEvaluatorCapture$ask K "kl:buri.apply-value"
        [buriKLambdaEvaluatorGlobal$enc_defs ds; buriKLambdaEvaluatorCapture$enc fv;
         buriKLambdaEvaluatorCapture$enc av; buriNative$Integer z] =
      SOME (buriKLambdaEvaluatorCapture$enc_verdict w)) /\
      buriKLambdaEvaluatorComplete$decided w)
End

Definition CG_def:
 CG ds P s n =
   (!es env k z g done e1 es'. es = e1::es' ==>
    EVERY buriKLambdaEvaluatorExtended$sub2 es ==>
    buriKLambdaEvaluatorExtended$okenv2 ds env ==> (&n:int) < z ==>
    halts P <|ctl := buriKLControl$Eval (buriKLambdaEvaluatorRefinement$tr_env env)
                                      (buriKLambdaEvaluatorRefinement$tr e1);
              kont := buriKLControl$KCallArgs g done (MAP buriKLambdaEvaluatorRefinement$tr es')
                        (buriKLambdaEvaluatorRefinement$tr_env env)::k;
              mem := s|> n ==>
    ?a F0. (!K. F0 <= K ==>
      buriKLambdaEvaluatorCapture$ask K "kl:buri.eval-args"
        [buriKLambdaEvaluatorGlobal$enc_defs ds;
         buriNative$L (MAP buriKLambdaEvaluatorCapture$enc_term es);
         buriKLambdaEvaluatorCapture$enc_env env; buriNative$Integer z] =
      SOME (buriKLambdaEvaluatorCapture$enc_args a)) /\
      (case a of
         buriKLambdaEvaluatorCapture$AVals vs =>
           EVERY (buriKLambdaEvaluatorExtended$ok2 ds) vs /\ LENGTH vs = LENGTH es
       | buriKLambdaEvaluatorCapture$AFail w => buriKLambdaEvaluatorComplete$decided w))
End

val goals = [
("exec_if", ``!p rho c a b x v.
   buriNativeComposition$executes p rho c x ==>
   buriNativeComposition$executes p rho (case x of Boolean F => b | _ => a) v ==>
   buriNativeComposition$executes p rho (buriNative$If c a b) v``),
 ("exec_and", ``!p rho a b x v.
   buriNativeComposition$executes p rho a x ==>
   (case x of Boolean F => v = Boolean F | _ => buriNativeComposition$executes p rho b v) ==>
   buriNativeComposition$executes p rho (buriNative$And a b) v``),
 ("exec_or", ``!p rho a b x v.
   buriNativeComposition$executes p rho a x ==>
   (case x of Boolean F => buriNativeComposition$executes p rho b v | _ => v = x) ==>
   buriNativeComposition$executes p rho (buriNative$Or a b) v``),
 ("step_exec", ``!k e rho v.
   buriEqualityInductionOracle$step buriKLambdaEvaluatorCapture$defined
     (buriKLambdaEvaluatorCapture$ask k) rho e = SOME v ==>
   buriNativeComposition$executes (buriNative$lookup buriKLambdaEvaluatorCapture$program) rho e v``),
("ask_run", ``!k name args r. buriKLambdaEvaluatorCapture$ask k name args = SOME r ==>
    ?n0. !n. n0 <= n ==>
      buriNative$run n buriKLambdaEvaluatorCapture$program name args = buriNative$Returned r``),
 ("halts_next", ``!P c n. halts P c n ==>
    (n = 0 /\ (?out. buriKLControl$next P c = MFinal out)) \/
    (?n' c'. n = SUC n' /\ buriKLControl$next P c = MTau c' /\ halts P c' n')``),
 ("halts_step", ``!P c c' n. buriKLControl$next P c = MTau c' ==>
    halts P c n ==> ?n'. n = SUC n' /\ halts P c' n'``),
 ("halts_tausn", ``!P j c c' n. tausn P j c c' ==> halts P c n ==>
    j <= n /\ halts P c' (n - j)``),
("taus_tausn", ``!P c c'. buriKLambdaEvaluatorRefinement$taus P c c' ==>
   ?j. tausn P j c c'``),
 ("halts_taus", ``!P c c' n. halts P c n ==> buriKLambdaEvaluatorRefinement$taus P c c' ==>
   ?j. j <= n /\ halts P c' j``),
 ("halts_wrong", ``!P c n w k s. halts P c n ==>
   buriKLambdaEvaluatorRefinement$taus P c <|ctl := buriKLControl$Wrong w; kont := k; mem := s|> ==> F``),
 ("krun_halts", ``!P m c $o. buriKLambdaEvaluatorRefinement$krun P m c () = VDone [] $o ==>
   ?n. n <= m /\ halts P c n``),
("gate_ok", ``!(z:int) r. 0 < z ==> buriKLambdaEvaluatorCapture$gate z r = r``),
 ("prim_spec_nb", ``!op vs. buriKLambdaEvaluatorPrimitives$prim_spec op vs <> WBudget``),
 ("Hst", ``!P. pure2 P ==> P.stack_limit = NONE``),
 ("wrap_eval", ``!ds P s.
    ds_ok ds ==> pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
    !e env k (z:int) n (F0:num) w0.
      sub2 e ==> okenv2 ds env ==> w0 <> WBudget ==>
      halts P <|ctl := buriKLControl$Eval (buriKLambdaEvaluatorRefinement$tr_env env)
                                           (buriKLambdaEvaluatorRefinement$tr e);
                kont := k; mem := s|> n ==>
      (!K. F0 <= K ==> buriKLambdaEvaluatorCapture$ask K "kl:buri.eval"
         [buriKLambdaEvaluatorGlobal$enc_defs ds; enc_term e; enc_env env; buriNative$Integer z] =
         SOME (enc_verdict w0)) ==>
      ?w (F1:num).
        (!K. F1 <= K ==> buriKLambdaEvaluatorCapture$ask K "kl:buri.eval"
           [buriKLambdaEvaluatorGlobal$enc_defs ds; enc_term e; enc_env env; buriNative$Integer z] =
           SOME (enc_verdict w)) /\
        decided w /\ buriKLambdaEvaluatorExtended$okv ds w /\
        buriKLambdaEvaluatorExtended$ev P s e env w``),
("main", ``!ds P s. ds_ok ds ==> pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !n. (!m. m < n ==> CE ds P s m /\ CA ds P s m /\ CG ds P s m) ==>
   CE ds P s n /\ CA ds P s n /\ CG ds P s n``),
 ("main_all", ``!ds P s. ds_ok ds ==> pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   !n. CE ds P s n /\ CA ds P s n /\ CG ds P s n``),
 ("klambda_complete", ``!ds e P s m out.
   ds_ok ds ==> sub2 e ==> pure2 P ==> buriKLambdaEvaluatorRefinement$prims s ==> defs s ds ==>
   buriKLambdaEvaluatorRefinement$krun P m
     <|ctl := buriKLControl$Eval [] (buriKLambdaEvaluatorRefinement$tr e); kont := []; mem := s|> () =
       VDone [] out ==>
   !z. (&m:int) < z ==>
   ?w n0. (!n. n0 <= n ==>
     buriNative$run n buriKLambdaEvaluatorCapture$program "kl:buri.eval"
       [buriKLambdaEvaluatorGlobal$enc_defs ds; enc_term e; enc_env []; buriNative$Integer z] =
       buriNative$Returned (enc_verdict w)) /\
   (case w of
      WRet v => out = Normal (buriKLambdaEvaluatorRefinement$tr_rv v)
    | WRaise msg => (?x. out = Error x /\ exn2 msg x)
    | _ => F)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorComplete.KLambdaEvaluatorComplete." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorComplete.KLambdaEvaluatorComplete." goals;
val _ = export_theory();
