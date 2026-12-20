open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverFormsInputTheory buriNativeTheory buriObserverEffectsTheory;
val _ = new_theory "buriObserverPipeline";
val _ = numLib.prefer_num();
val _ = hide "invoke";
val _ = hide "source";
Definition P_def:
 P = buriNative$lookup buriObserverFormsInput$observer_forms_program
End

Definition operation_def:
 operation frontend compiler activate name args =
   (case (name,args) of
      ("kl:shen.shen->kl-h",[source]) =>
        (\st. buriObserverEffects$Out (frontend source) st
                [buriObserverEffects$Frontend source (frontend source)])
    | _ => buriObserverEffects$dispatch compiler activate name args)
End

Definition invoke_def:
 invoke fuel frontend compiler activate args previous =
   (case P "kl:buri.observe-forms" of
      SOME d => buriObserverEffects$eval_with fuel P (operation frontend compiler activate)
                  (buriNative$arguments (buriNative$params d) [args]) (buriNative$body d) previous
    | NONE => buriObserverEffects$Out buriNative$Unsupported previous [])
End

Definition publish_def:
 publish name args b target previous =
   buriNative$Pair (buriNative$L [buriObserverEffects$form (buriNative$Symbol name) args b;target]) previous
End

Definition installed_trace_def:
 installed_trace name args b target result previous =
   [buriObserverEffects$Arity (buriNative$Symbol name) (buriNative$Integer (&(LENGTH args)));
    buriObserverEffects$Compile (buriObserverEffects$form (buriNative$Symbol name) args b)
      (buriNative$Returned target);
    buriObserverEffects$Activate target (buriNative$Returned result);
    buriObserverEffects$ReadRecords;
    buriObserverEffects$WriteRecords (publish name args b target previous)]
End

Definition input_def:
 input a b c = buriNative$L [buriNative$L [buriNative$Symbol "tc";buriNative$Symbol "-"];a;b;c]
End

Definition forms_rho_def:
 forms_rho a b c = buriNative$arguments ["V5972"] [input a b c]
End

Definition source_at_def:
 source_at k = FUNPOW (\v. buriNative$Call "cdr" [v]) k (buriNative$Var "V5972")
End

Definition stage_def:
 stage k = buriNative$Call "kl:buri.install-observed"
   [buriNative$Call "kl:shen.shen->kl-h" [buriNative$Call "car" [source_at k]]]
End

Definition loader_body_def:
 loader_body =
   case buriObserverPipeline$P "kl:buri.observe-forms" of
     SOME d => buriNative$body d
   | NONE => buriNative$Lit buriNative$Nil
End

Definition loader_guard_def:
 loader_guard =
   case loader_body of
     buriNative$If c _ _ => c
   | _ => buriNative$Lit (buriNative$Boolean F)
End

Definition prepend_def:
 prepend events (buriObserverEffects$Out r st es) =
   buriObserverEffects$Out r st (events ++ es)
End

val goals = [
("install_success", ``!n frontend compiler activate name args body target result previous.
   compiler (form (Symbol name) args body) = Returned target ==>
   activate target = Returned result ==>
   eval_with (30+n) P (operation frontend compiler activate)
     (arguments ["V5962"] [form (Symbol name) args body])
     (buriNative$body (case P "kl:buri.install-observed" of
                        SOME d => d | NONE => Def [] (Lit Nil))) previous =
   Out (Returned (Symbol name)) (publish name args body target previous)
     (installed_trace name args body target result previous)``),
 ("source_read_stage", ``!frontend compiler activate a b c previous.
   eval_with 32 P (operation frontend compiler activate) (forms_rho a b c)
     (Call "kl:shen.shen->kl-h" [Call "car" [source_at 1]]) previous =
   Out (frontend a) previous [Frontend a (frontend a)]``),
 ("unary_call_step", ``!n p op rho name arg previous.
   eval_with (SUC n) p op rho (Call name [arg]) previous =
   buriObserverEffects$bind (eval_with n p op rho arg)
     (λv. case p name of
            SOME d => if LENGTH (params d) = 1 then
                        eval_with n p op (arguments (params d) [v]) (buriNative$body d)
                      else return_result Unsupported
          | NONE => op name [v]) previous``),
 ("frontend_stage", ``!frontend compiler activate a b c k source previous.
   oEL k [a;b;c] = SOME source ==>
   eval_with 33 P (operation frontend compiler activate) (forms_rho a b c)
     (Call "kl:shen.shen->kl-h" [Call "car" [source_at (SUC k)]]) previous =
   Out (frontend source) previous [Frontend source (frontend source)]``),
("stage_success", ``!frontend compiler activate a b c k source name args body target result previous.
    oEL k [a;b;c] = SOME source ==>
    frontend source = Returned (form (Symbol name) args body) ==>
    compiler (form (Symbol name) args body) = Returned target ==>
    activate target = Returned result ==>
    eval_with 34 P (operation frontend compiler activate) (forms_rho a b c) (stage (SUC k)) previous =
    Out (Returned (Symbol name)) (publish name args body target previous)
      (Frontend source (Returned (form (Symbol name) args body)) ::
       installed_trace name args body target result previous)``),
 ("loader_shape", ``loader_body = If loader_guard (Call "begin" [stage 1;stage 2;stage 3])
    (Call "error" [Lit (Symbol "buri.observe-forms");
                   Lit (Text "Observed loader requires tc- and three definitions")])``),
 ("guard_true", ``!frontend compiler activate a b c previous.
    eval_with 35 P (operation frontend compiler activate) (forms_rho a b c) loader_guard previous =
    Out (Returned (Boolean T)) previous []``),
 ("loader_step", ``!frontend compiler activate a b c previous.
    invoke 36 frontend compiler activate (input a b c) previous =
    eval_with 35 P (operation frontend compiler activate) (forms_rho a b c)
      (Call "begin" [stage 1;stage 2;stage 3]) previous``),
("begin_three", ``!n frontend compiler activate rho a b c previous.
   eval_with (SUC n) P (operation frontend compiler activate) rho (Call "begin" [a;b;c]) previous =
   buriObserverEffects$bind (eval_with n P (operation frontend compiler activate) rho a) (λx.
   buriObserverEffects$bind (eval_with n P (operation frontend compiler activate) rho b) (λy.
   buriObserverEffects$bind (eval_with n P (operation frontend compiler activate) rho c) (λz.
   operation frontend compiler activate "begin" [x;y;z]))) previous``),
 ("bind_success", ``!m k previous v updated events.
   m previous = Out (Returned v) updated events ==>
   buriObserverEffects$bind m k previous = prepend events (k v updated)``),
 ("captured_three_installs", ``!frontend compiler activate a b c
   name1 args1 body1 target1 result1 name2 args2 body2 target2 result2 name3 args3 body3 target3 result3 previous.
   frontend a = Returned (form (Symbol name1) args1 body1) ==>
   compiler (form (Symbol name1) args1 body1) = Returned target1 ==> activate target1 = Returned result1 ==>
   frontend b = Returned (form (Symbol name2) args2 body2) ==>
   compiler (form (Symbol name2) args2 body2) = Returned target2 ==> activate target2 = Returned result2 ==>
   frontend c = Returned (form (Symbol name3) args3 body3) ==>
   compiler (form (Symbol name3) args3 body3) = Returned target3 ==> activate target3 = Returned result3 ==>
   let state1 = publish name1 args1 body1 target1 previous in
   let state2 = publish name2 args2 body2 target2 state1 in
   let state3 = publish name3 args3 body3 target3 state2 in
   invoke 36 frontend compiler activate (input a b c) previous =
   Out (Returned (Symbol name3)) state3
   ((Frontend a (Returned (form (Symbol name1) args1 body1))::installed_trace name1 args1 body1 target1 result1 previous) ++
   ((Frontend b (Returned (form (Symbol name2) args2 body2))::installed_trace name2 args2 body2 target2 result2 state1) ++
   (Frontend c (Returned (form (Symbol name3) args3 body3))::installed_trace name3 args3 body3 target3 result3 state2)))``),
 ("stage_frontend_failure", ``!frontend compiler activate a b c k source failure previous.
   (if k < LENGTH [a;b;c] then SOME (EL k [a;b;c]) else NONE) = SOME source ==>
   frontend source = failure ==> buriObserverEffects$failed failure ==>
   eval_with 34 P (operation frontend compiler activate) (forms_rho a b c) (stage (SUC k)) previous =
   Out failure previous [Frontend source failure]``),
("bind_failure", ``!m k previous failure events.
    m previous = Out failure previous events ==> failed failure ==>
    buriObserverEffects$bind m k previous = Out failure previous events``),
 ("captured_frontend_failure", ``!frontend compiler activate a b c failure previous.
    frontend a = failure ==> failed failure ==>
    buriObserverPipeline$invoke 36 frontend compiler activate (input a b c) previous =
      Out failure previous [Frontend a failure]``),
 ("captured_second_frontend_failure", ``!frontend compiler activate a b c
    name args body target result failure previous.
    frontend a = Returned (form (Symbol name) args body) ==>
    compiler (form (Symbol name) args body) = Returned target ==>
    activate target = Returned result ==> frontend b = failure ==> failed failure ==>
    buriObserverPipeline$invoke 36 frontend compiler activate (input a b c) previous =
    Out failure (publish name args body target previous)
      ((Frontend a (Returned (form (Symbol name) args body)) ::
        installed_trace name args body target result previous) ++ [Frontend b failure])``),
 ("install_compile_failure", ``!n frontend compiler activate name args body failure previous.
    compiler (form (Symbol name) args body) = failure ==> failed failure ==>
    eval_with (30+n) P (operation frontend compiler activate)
      (buriNative$arguments ["V5962"] [form (Symbol name) args body])
      (buriNative$body (case P "kl:buri.install-observed" of
        SOME d => d | NONE => Def [] (Lit Nil))) previous =
    Out failure previous [Arity (Symbol name) (Integer (&(LENGTH args)));
                          Compile (form (Symbol name) args body) failure]``),
("stage_compile_failure", ``!frontend compiler activate a b c k source name args body failure previous.
   oEL k [a;b;c] = SOME source ==>
   frontend source = Returned (form (Symbol name) args body) ==>
   compiler (form (Symbol name) args body) = failure ==> failed failure ==>
   eval_with 34 P (operation frontend compiler activate) (forms_rho a b c) (stage (SUC k)) previous =
   Out failure previous
     [Frontend source (Returned (form (Symbol name) args body));
      Arity (Symbol name) (Integer (&(LENGTH args)));
      Compile (form (Symbol name) args body) failure]``),
 ("captured_third_compile_failure", ``!frontend compiler activate a b c
   name1 args1 body1 target1 result1 name2 args2 body2 target2 result2 name3 args3 body3 failure previous.
   frontend a = Returned (form (Symbol name1) args1 body1) ==>
   compiler (form (Symbol name1) args1 body1) = Returned target1 ==> activate target1 = Returned result1 ==>
   frontend b = Returned (form (Symbol name2) args2 body2) ==>
   compiler (form (Symbol name2) args2 body2) = Returned target2 ==> activate target2 = Returned result2 ==>
   frontend c = Returned (form (Symbol name3) args3 body3) ==>
   compiler (form (Symbol name3) args3 body3) = failure ==> failed failure ==>
   (let state1 = publish name1 args1 body1 target1 previous in
    let state2 = publish name2 args2 body2 target2 state1 in
    invoke 36 frontend compiler activate (input a b c) previous = Out failure state2
      ((Frontend a (Returned (form (Symbol name1) args1 body1))::
         installed_trace name1 args1 body1 target1 result1 previous) ++
       ((Frontend b (Returned (form (Symbol name2) args2 body2))::
          installed_trace name2 args2 body2 target2 result2 state1) ++
        [Frontend c (Returned (form (Symbol name3) args3 body3));
         Arity (Symbol name3) (Integer (&(LENGTH args3)));
         Compile (form (Symbol name3) args3 body3) failure])))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ObserverPipeline.ObserverPipeline." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ObserverPipeline.ObserverPipeline." goals;
val _ = export_theory();
