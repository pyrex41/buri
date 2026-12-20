open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverPipelineTheory buriEffectContractTheory buriNativeTheory buriObserverEffectsTheory;
val _ = new_theory "buriObserverTotal";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["source"];
Definition install_expected_def:
 install_expected compiler activate name args b previous =
   let src = buriObserverEffects$form (buriNative$Symbol name) args b in
   let events = [buriObserverEffects$Arity (buriNative$Symbol name) (buriNative$Integer (&(LENGTH args)));
                 buriObserverEffects$Compile src (compiler src)] in
   case compiler src of
     buriNative$Returned target =>
       (case activate target of
          buriNative$Returned v =>
            let updated = buriObserverPipeline$publish name args b target previous in
            buriObserverEffects$Out (buriNative$Returned (buriNative$Symbol name)) updated
              (events ++ [buriObserverEffects$Activate target (buriNative$Returned v);buriObserverEffects$ReadRecords;buriObserverEffects$WriteRecords updated])
        | failure => buriObserverEffects$Out failure previous (events ++ [buriObserverEffects$Activate target failure]))
   | failure => buriObserverEffects$Out failure previous events
End

Definition admitted_translation_def:
 admitted_translation r name args b <=>
   (case r of buriNative$Returned v => v = buriObserverEffects$form (buriNative$Symbol name) args b | _ => T)
End

Definition stage_expected_def:
 stage_expected frontend compiler activate src name args b previous =
   case frontend src of
     buriNative$Returned v => buriObserverPipeline$prepend [buriObserverEffects$Frontend src (buriNative$Returned v)]
       (install_expected compiler activate name args b previous)
   | failure => buriObserverEffects$Out failure previous [buriObserverEffects$Frontend src failure]
End

Definition expected_three_def:
 expected_three frontend compiler activate a b c name1 args1 body1 name2 args2 body2 name3 args3 body3 =
   buriObserverEffects$bind (stage_expected frontend compiler activate a name1 args1 body1) (\_.
   buriObserverEffects$bind (stage_expected frontend compiler activate b name2 args2 body2) (\_.
   buriObserverEffects$bind (stage_expected frontend compiler activate c name3 args3 body3) buriObserverEffects$ret))
End

val goals = [
("install_activation_failure", ``!n frontend compiler activate name args body target failure previous.
    compiler (form (Symbol name) args body) = Returned target ==>
    activate target = failure ==> failed failure ==>
    eval_with (30+n) buriObserverPipeline$P (buriObserverPipeline$operation frontend compiler activate)
      (buriNative$arguments ["V5962"] [form (Symbol name) args body])
      (buriNative$body (case buriObserverPipeline$P "kl:buri.install-observed" of
        SOME d => d | NONE => Def [] (Lit Nil))) previous =
    Out failure previous [Arity (Symbol name) (Integer (&(LENGTH args)));
      Compile (form (Symbol name) args body) (Returned target); Activate target failure]``),
 ("installer_all_outcomes", ``!n frontend compiler activate name args body previous.
    eval_with (30+n) buriObserverPipeline$P (buriObserverPipeline$operation frontend compiler activate)
      (buriNative$arguments ["V5962"] [form (Symbol name) args body])
      (buriNative$body (case buriObserverPipeline$P "kl:buri.install-observed" of
        SOME d => d | NONE => Def [] (Lit Nil))) previous =
    install_expected compiler activate name args body previous``),
 ("stage_all_outcomes", ``!frontend compiler activate a b c k source name args body previous.
    oEL k [a;b;c] = SOME source ==> admitted_translation (frontend source) name args body ==>
    eval_with 34 buriObserverPipeline$P (buriObserverPipeline$operation frontend compiler activate)
      (buriObserverPipeline$forms_rho a b c) (buriObserverPipeline$stage (SUC k)) previous =
    stage_expected frontend compiler activate source name args body previous``),
 ("captured_loader_all_outcomes", ``!frontend compiler activate a b c
    name1 args1 body1 name2 args2 body2 name3 args3 body3 previous.
    admitted_translation (frontend a) name1 args1 body1 ==>
    admitted_translation (frontend b) name2 args2 body2 ==>
    admitted_translation (frontend c) name3 args3 body3 ==>
    buriObserverPipeline$invoke 36 frontend compiler activate (buriObserverPipeline$input a b c) previous =
    expected_three frontend compiler activate a b c name1 args1 body1 name2 args2 body2 name3 args3 body3 previous``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ObserverTotal.ObserverTotal." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ObserverTotal.ObserverTotal." goals;
val _ = export_theory();
