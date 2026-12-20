open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeRuntimeTheory buriNativeSimulationTheory buriPureEffectBridgeTheory buriNativeTheory;
val _ = new_theory "buriNativeReverse";
val _ = numLib.prefer_num();

Definition apply_result_def:
 apply_result fuel p name vs =
   case p name of
     SOME d => if LENGTH (buriNative$params d) = LENGTH vs then
                 buriNative$eval fuel p (buriNative$arguments (buriNative$params d) vs) (buriNative$body d)
               else buriNative$Unsupported
   | NONE => buriNative$external name vs
End

Definition finish_def:
 (finish fuel p [] r = r) /\
 (finish fuel p (frame::k) r =
   case r of
     buriNative$Returned v =>
       (case frame of
          buriNativeRuntime$Choose rho a b =>
            finish fuel p k (buriNative$eval fuel p rho (case v of buriNative$Boolean F => b | _ => a))
        | buriNativeRuntime$Bind rho name b =>
            finish fuel p k (buriNative$eval fuel p (buriNative$bind rho name v) b)
        | buriNativeRuntime$Conjoin rho b =>
            finish fuel p k (case v of buriNative$Boolean F => buriNative$Returned v | _ => buriNative$eval fuel p rho b)
        | buriNativeRuntime$Disjoin rho b =>
            finish fuel p k (case v of buriNative$Boolean F => buriNative$eval fuel p rho b | _ => buriNative$Returned v)
        | buriNativeRuntime$Arguments rho name rest acc =>
            (case buriNativeSimulation$many fuel p rho rest of
               buriNative$Values vs => finish fuel p k (apply_result fuel p name (REVERSE (v::acc) ++ vs))
             | buriNative$ArgumentFailure err => err))
   | _ => r)
End

Definition meaning_def:
 meaning fuel p m =
   case m of
     (buriNativeRuntime$Enter rho e,k) => finish fuel p k (buriNative$eval fuel p rho e)
   | (buriNativeRuntime$Deliver v,k) => finish fuel p k (buriNative$Returned v)
   | (buriNativeRuntime$Fault (buriNative$Returned _),_) => buriNative$Unsupported
   | (buriNativeRuntime$Fault r,_) => r
End

Definition eval_diverges_def:
 eval_diverges p rho e <=> !fuel. buriNative$eval fuel p rho e = buriNative$Exhausted
End

Definition machine_diverges_def:
 machine_diverges p rho e <=> !steps. buriNativeRuntime$execute steps p (buriNativeRuntime$Enter rho e,[]) = buriNative$Exhausted
End

val goals = [
("finish_exhausted", ``!fuel p k. finish fuel p k Exhausted = Exhausted``),
 ("many_monotone", ``!es n m p rho r.
    n <= m ==> buriNativeSimulation$many n p rho es = r ==>
    r <> ArgumentFailure Exhausted ==> buriNativeSimulation$many m p rho es = r``),
 ("apply_monotone", ``!n m p name vs r.
    n <= m ==> apply_result n p name vs = r ==> r <> Exhausted ==>
    apply_result m p name vs = r``),
 ("finish_input_complete", ``!fuel p k r out.
    finish fuel p k r = out ==> out <> Exhausted ==> r <> Exhausted``),
 ("finish_monotone", ``!k n m p r out.
    n <= m ==> finish n p k r = out ==> out <> Exhausted ==> finish m p k r = out``),
 ("apply_meaning", ``!fuel p name vs k.
    meaning fuel p (buriNativeRuntime$apply p name vs k) =
    finish fuel p k (apply_result fuel p name vs)``),
 ("enter_step_meaning", ``!fuel p rho e k next.
    buriNativeRuntime$step p (Enter rho e,k) = SOME next ==>
    meaning fuel p next = finish fuel p k (buriNative$eval (SUC fuel) p rho e)``),
 ("arguments_step_meaning", ``!fuel p rho name remaining acc k v.
    meaning fuel p (Deliver v,Arguments rho name remaining acc::k) =
    meaning fuel p (case remaining of
      [] => buriNativeRuntime$apply p name (REVERSE (v::acc)) k
    | a::rest => (Enter rho a,Arguments rho name rest (v::acc)::k))``),
("deliver_step_meaning", ``!fuel p v k next.
   buriNativeRuntime$step p (Deliver v,k) = SOME next ==>
   meaning fuel p (Deliver v,k) = meaning fuel p next``),
 ("step_backward_complete", ``!n p start next r.
   buriNativeRuntime$step p start = SOME next ==> meaning n p next = r ==>
   r <> Exhausted ==> ?m. meaning m p start = r``),
 ("enter_has_step", ``!p rho e k. ?next.
   buriNativeRuntime$step p (Enter rho e,k) = SOME next``),
 ("deliver_has_step", ``!p v f k. ?next.
   buriNativeRuntime$step p (Deliver v,f::k) = SOME next``),
 ("execution_has_evaluator_meaning", ``!steps p start r.
   buriNativeRuntime$execute steps p start = r ==> r <> Exhausted ==>
   ?fuel. meaning fuel p start = r``),
 ("machine_result_has_evaluation", ``!steps p rho e r.
   buriNativeRuntime$execute steps p (Enter rho e,[]) = r ==> r <> Exhausted ==>
   ?fuel. buriNative$eval fuel p rho e = r``),
 ("evaluator_machine_equivalence", ``!p rho e r. r <> Exhausted ==>
   ((?fuel. buriNative$eval fuel p rho e = r) <=>
    (?steps. buriNativeRuntime$execute steps p (Enter rho e,[]) = r))``),
 ("divergence_equivalence", ``!p rho e.
   eval_diverges p rho e <=> machine_diverges p rho e``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeReverse.NativeReverse." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeReverse.NativeReverse." goals;
val _ = export_theory();
