open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriOrderCallCorrectTheory buriCheckedFileIOTheory buriEffectContractTheory buriObserverPipelineTheory buriNativeTheory buriObserverEffectsTheory;
val _ = new_theory "buriFreshSupply";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P", "operation", "run", "rho", "guard"];
Definition P_def:
 P = buriNative$lookup buriOrderCallCorrect$program
End

Definition operation_def:
 operation generate name args =
   (case (name,args) of
      ("kl:gensym",[buriNative$Symbol "arg"]) => generate
    | _ => buriOrderCallCorrect$operation "unused-generator" name args)
End

Definition run_def:
 run fuel generate used previous =
   (case buriFreshSupply$P "kl:_scm.fresh-call-variable" of
      SOME d => buriObserverEffects$eval_with fuel buriFreshSupply$P
                  (buriFreshSupply$operation generate)
                  (buriNative$arguments (buriNative$params d) [used])
                  (buriNative$body d) previous
    | NONE => buriObserverEffects$Out buriNative$Unsupported previous [])
End

Definition rho_def:
 rho used = buriNative$arguments ["V5973"] [used]
End

Definition guard_def:
 guard = buriNative$Call "eqv?"
   [buriNative$Lit (buriNative$Integer 0);
    buriNative$Call "kl:occurrences" [buriNative$Var "W5974";buriNative$Var "V5973"]]
End

Definition count_result_def:
 count_result candidate used =
   (case candidate of
      buriNative$Symbol name => buriNative$Returned
        (buriNative$Boolean ((0:int) = &(buriOrderCallCorrect$occurrences name used)))
    | _ => buriNative$Unsupported)
End

Definition expected_iteration_def:
 expected_iteration fuel generate used previous =
   (case generate previous of
      buriObserverEffects$Out (buriNative$Returned (buriNative$Symbol name)) updated events =>
        if (0:int) = &(buriOrderCallCorrect$occurrences name used) then
          buriObserverEffects$Out (buriNative$Returned (buriNative$Symbol name)) updated events
        else buriObserverPipeline$prepend events (buriFreshSupply$run fuel generate used updated)
    | buriObserverEffects$Out (buriNative$Returned _) updated events =>
        buriObserverEffects$Out buriNative$Unsupported updated events
    | other => other)
End

Definition list_generator_def:
 list_generator previous =
   (case previous of
      buriNative$Pair (buriNative$Symbol name) rest =>
        buriObserverEffects$Out (buriNative$Returned (buriNative$Symbol name)) rest []
    | buriNative$Nil => buriObserverEffects$Out buriNative$Exhausted buriNative$Nil []
    | _ => buriObserverEffects$Out buriNative$Unsupported previous [])
End

val goals = [
("generate_stage", ``!n generate used previous.
   buriObserverEffects$eval_with (SUC (SUC n)) buriFreshSupply$P (buriFreshSupply$operation generate)
     (rho used) (Call "kl:gensym" [Lit (Symbol "arg")]) previous = generate previous``),
 ("guard_stage", ``!n generate used candidate previous.
   buriObserverEffects$eval_with (SUC (SUC (SUC n))) buriFreshSupply$P (buriFreshSupply$operation generate)
     (buriNative$bind (rho used) "W5974" candidate) buriFreshSupply$guard previous =
   Out (count_result candidate used) previous []``),
 ("recurse_stage", ``!n generate used candidate previous.
   buriObserverEffects$eval_with (SUC (SUC (SUC n))) buriFreshSupply$P (buriFreshSupply$operation generate)
     (buriNative$bind (rho used) "W5974" candidate)
     (Call "kl:_scm.fresh-call-variable" [Var "V5973"]) previous =
   buriFreshSupply$run (SUC (SUC n)) generate used previous``),
 ("captured_iteration", ``!n generate used previous.
   buriFreshSupply$run (SUC (SUC (SUC (SUC (SUC n))))) generate used previous =
   expected_iteration (SUC (SUC n)) generate used previous``),
("generator_failure_propagates", ``!n generate used previous failure updated events.
   generate previous = Out failure updated events ==> failed failure ==>
   buriFreshSupply$run (SUC (SUC (SUC (SUC (SUC n))))) generate used previous =
   Out failure updated events``),
 ("low_guard", ``!generate used candidate previous.
   eval_with 2 buriFreshSupply$P (buriFreshSupply$operation generate)
     (buriNative$bind (buriFreshSupply$rho used) "W5974" candidate)
     buriFreshSupply$guard previous = Out Exhausted previous []``),
 ("budget_four_no_return", ``!generate used previous candidate.
   answer (buriFreshSupply$run 4 generate used previous) <> Returned candidate``),
 ("run_monotone", ``!n m generate used previous out.
   buriFreshSupply$run n generate used previous = out ==> answer out <> Exhausted ==>
   n <= m ==> buriFreshSupply$run m generate used previous = out``),
 ("low_budget_no_return", ``!fuel generate used previous candidate.
   fuel < 5 ==> answer (buriFreshSupply$run fuel generate used previous) <> Returned candidate``),
 ("successful_candidate_is_absent", ``!fuel generate used previous candidate updated events.
   buriFreshSupply$run fuel generate used previous = Out (Returned candidate) updated events ==>
   ?name. candidate = Symbol name /\ buriOrderCallCorrect$occurrences name used = 0``),
 ("finite_supply_finds_first_absent", ``!prefix selected suffix used.
   EVERY (\name. 0 < buriOrderCallCorrect$occurrences name used) prefix ==>
   buriOrderCallCorrect$occurrences selected used = 0 ==>
   buriFreshSupply$run (5 + 3 * LENGTH prefix) list_generator used
     (L (MAP Symbol (prefix ++ (selected::suffix)))) =
   Out (Returned (Symbol selected)) (L (MAP Symbol suffix)) []``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL FreshSupply.FreshSupply." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "FreshSupply.FreshSupply." goals;
val _ = export_theory();
