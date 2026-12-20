open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriEqualityTheory buriNativeRuntimeTheory buriNativeReverseTheory buriNativeTestsTheory buriObserverEffectsTheory buriEffectContractTheory buriCallRefinementTheory buriPureEffectBridgeTheory buriStockDivisionGeneralTheory buriFreshSupplyTheory buriEqualityAdmissionTheory buriEqualityCoreCorrectTheory buriObserverPipelineTheory buriObserverTotalTheory buriNativeTheory;
val _ = new_theory "buriStageTests";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["empty", "no_code", "source", "target", "capture_env",
  "loop_body", "loop_program", "failing_generator", "failed", "named_form",
  "failing_frontend", "failing_backend", "failing_activation", "loader", "records_count", "failure_metrics"];

Definition empty_def:
 empty = (λx:string. (NONE:buriNative$value option))
End

Definition no_code_def:
 no_code = (λname:string. (NONE:buriNative$definition option))
End

Definition source_def:
 source = buriNative$Call "+" [buriNative$Lit (buriNative$Integer 1); buriNative$Lit (buriNative$Integer 2)]
End

Definition target_def:
 target = buriNative$Let "tmp" (buriNative$Lit (buriNative$Integer 1))
   (buriNative$Call "+" [buriNative$Var "tmp"; buriNative$Lit (buriNative$Integer 2)])
End

Definition capture_env_def:
 capture_env = buriNative$bind empty "tmp" (buriNative$Integer 99)
End

Definition loop_body_def:
 loop_body = buriNative$Call "loop" []
End

Definition loop_program_def:
 loop_program name = if name = "loop" then SOME (buriNative$Def [] loop_body) else NONE
End

Definition failing_generator_def:
 failing_generator (st:buriNative$value) =
   buriObserverEffects$Out (buriNative$Raised (buriNative$Symbol "generator") (buriNative$Text "failed"))
     (buriNative$Symbol "changed") [buriObserverEffects$ReadRecords]
End

Definition failed_def:
 failed = buriNative$Raised (buriNative$Symbol "failed") (buriNative$Text "error")
End

Definition named_form_def:
 named_form name = buriObserverEffects$form (buriNative$Symbol name) [] buriNative$Nil
End

Definition failing_frontend_def:
 failing_frontend (phase:num) failureName v =
   case v of
     buriNative$Symbol name =>
       if phase = 0 /\ name = failureName then failed else buriNative$Returned (named_form name)
   | _ => buriNative$Unsupported
End

Definition failing_backend_def:
 failing_backend (phase:num) failureName v =
   if phase = 1 /\ buriNative$same v (named_form failureName) then failed else buriNative$Returned v
End

Definition failing_activation_def:
 failing_activation (phase:num) failureName v =
   if phase = 2 /\ buriNative$same v (named_form failureName) then failed else buriNative$Returned buriNative$Nil
End

Definition loader_def:
 loader phase failureName =
   buriObserverPipeline$invoke 36 (failing_frontend phase failureName) (failing_backend phase failureName)
     (failing_activation phase failureName)
     (buriObserverPipeline$input (buriNative$Symbol "a") (buriNative$Symbol "b") (buriNative$Symbol "c"))
     buriNative$Nil
End

Definition records_count_def:
 records_count res =
   case buriNative$elements (buriObserverEffects$records res) of SOME xs => LENGTH xs | NONE => 99
End

Definition failure_metrics_def:
 failure_metrics = FLAT (MAP (λphase. MAP (λfailureName.
   let res = loader phase failureName in
     ((buriObserverEffects$answer res,LENGTH (buriObserverEffects$trace res)),records_count res))
   ["a";"b";"c"]) [0;1;2])
End

val goals = [
("source_budget_two", ``
   buriObserverEffects$answer (buriObserverEffects$eval_with 2 no_code
     buriPureEffectBridge$operation buriStageTests$empty buriStageTests$source Nil) =
   Returned (Integer 3)``),
 ("target_budget_two_exhausts", ``
   buriObserverEffects$answer (buriObserverEffects$eval_with 2 no_code
     buriPureEffectBridge$operation buriStageTests$empty buriStageTests$target Nil) = Exhausted``),
 ("target_budget_three", ``
   buriObserverEffects$answer (buriObserverEffects$eval_with 3 no_code
     buriPureEffectBridge$operation buriStageTests$empty buriStageTests$target Nil) =
   Returned (Integer 3)``),
 ("unsafe_capture_changes_behavior", ``
   (buriNative$eval 6 no_code capture_env (Call "cons" [Lit (Integer 1); Var "tmp"]),
    buriNative$eval 6 no_code capture_env
      (Let "tmp" (Lit (Integer 1)) (Call "cons" [Var "tmp"; Var "tmp"]))) =
   (Returned (Pair (Integer 1) (Integer 99)), Returned (Pair (Integer 1) (Integer 1)))``),
 ("fresh_premise_rejects_capture", ``~(buriCallRefinement$fresh "tmp" [Var "tmp"])``),
 ("loop_evaluator_never_completes", ``
   buriNativeReverse$eval_diverges loop_program buriStageTests$empty loop_body``),
 ("loop_machine_never_completes", ``
   buriNativeReverse$machine_diverges loop_program buriStageTests$empty loop_body``),
 ("changing_generator_skips_collisions", ``
   buriFreshSupply$run 11 buriFreshSupply$list_generator (L [Symbol "x"; Symbol "y"])
     (L [Symbol "x"; Symbol "y"; Symbol "z"]) =
   buriObserverEffects$Out (Returned (Symbol "z")) Nil []``),
("generator_failure_retains_effects", ``
   buriFreshSupply$run 5 failing_generator Nil Nil =
   Out (Raised (Symbol "generator") (Text "failed")) (Symbol "changed") [ReadRecords]``),
 ("generator_wrong_type_not_accepted", ``
   buriFreshSupply$run 5 (\st. Out (Returned (Integer 7)) Nil []) Nil Nil =
   Out Unsupported Nil []``),
 ("negative_divisor_profile", ``
   buriStockDivisionGeneral$signed_ratio 5 (-2) = SOME (Fraction (-5) 1)``),
 ("signed_zero_error_preserved", ``
   buriStockDivisionGeneral$invoke
     (buriStockDivisionGeneral$exact_divide (Raised (Symbol "/") (Text "zero")))
     buriNative$integral (\v. Unsupported) (Integer 1) (Integer 0) =
   Out (Raised (Symbol "/") (Text "zero")) Nil []``),
 ("raw_refl_accepted", ``
   buriEqualityAdmission$check_raw (buriEqualityCoreCorrect$certificate
     (buriEquality$Refl (buriEquality$EVar 0))) =
   buriEqualityAdmission$AcceptedEquation (buriEquality$EVar 0) (buriEquality$EVar 0)``),
 ("raw_mismatch_invalid_derivation", ``
   buriEqualityAdmission$check_raw (buriEqualityCoreCorrect$certificate
     (buriEquality$Trans (buriEquality$Refl (buriEquality$EVar 0))
                         (buriEquality$Refl (buriEquality$EVar 1)))) =
   buriEqualityAdmission$InvalidDerivation``),
 ("raw_negative_index_outside_profile", ``
   buriEqualityAdmission$check_raw (L [Symbol "refl"; L [Symbol "var"; Integer (-1)]]) =
   buriEqualityAdmission$OutsideCertificateProfile``),
 ("raw_instance_outside_profile", ``
   buriEqualityAdmission$check_raw (buriEqualityCoreCorrect$certificate (buriEquality$Instance 0 [])) =
   buriEqualityAdmission$OutsideCertificateProfile``),
 ("raw_eval_payload_outside_profile", ``
   buriEqualityAdmission$check_raw (L [Symbol "refl"; L [Symbol "eval-kl"; Symbol "payload"]]) =
   buriEqualityAdmission$OutsideCertificateProfile``),
 ("every_loader_failure_position", ``failure_metrics =
   [((failed,1),0); ((failed,7),1); ((failed,13),2);
    ((failed,3),0); ((failed,9),1); ((failed,15),2);
    ((failed,4),0); ((failed,10),1); ((failed,16),2)]``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL StageTests.StageTests." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "StageTests.StageTests." goals;
val _ = export_theory();
