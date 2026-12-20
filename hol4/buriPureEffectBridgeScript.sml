open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeTheory buriNativeSimulationTheory buriObserverEffectsTheory buriEffectContractTheory buriCallRefinementTheory;
val _ = new_theory "buriPureEffectBridge";
val _ = numLib.prefer_num();
Definition operation_def:
 operation name vs = buriObserverEffects$return_result (buriNative$external name vs)
End

val goals = [
("pure_bind",
  ``!r k st. buriObserverEffects$bind (return_result r) k st =
    (case r of Returned v => k v st | _ => Out r st [])``),
 ("many_erases",
  ``!fuel p rho.
    (!e st. eval_with fuel p operation rho e st =
      Out (buriNative$eval fuel p rho e) st []) ==>
    !es k st. buriEffectContract$many fuel p operation rho es k st =
      (case buriNativeSimulation$many fuel p rho es of
         Values vs => k vs st
       | ArgumentFailure r => Out r st [])``),
 ("pure_erasure",
  ``!fuel p rho e st. eval_with fuel p operation rho e st =
    Out (buriNative$eval fuel p rho e) st []``),
 ("result_monotone",
  ``!n p rho e r. buriNative$eval n p rho e = r ==> r <> Exhausted ==>
    !m. n <= m ==> buriNative$eval m p rho e = r``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL PureEffectBridge.PureEffectBridge." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "PureEffectBridge.PureEffectBridge." goals;
val _ = export_theory();
