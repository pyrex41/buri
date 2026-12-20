open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory pairTheory buriCheckedFileIOTheory buriNativeTheory buriObserverEffectsTheory buriEffectContractTheory;
val _ = new_theory "buriCallRefinement";
val _ = numLib.prefer_num();
Definition fresh_def:
 fresh name args <=>
   !e. MEM e args ==> ~MEM name (buriEffectContract$variables e)
End

Definition observes_def:
 observes p operation rho e st out <=>
   buriEffectContract$completed out /\
   (?n. buriObserverEffects$eval_with n p operation rho e st = out)
End

Definition never_completes_def:
 never_completes p operation rho e st <=>
   !out. ~observes p operation rho e st out
End

val goals = [
("bind_return", ``!v k st. buriObserverEffects$bind (ret v) k st = k v st``),
 ("lifted_tail", ``!n p op rho name v f args st.
   fresh name args ==>
   eval_with (SUC (SUC n)) p op (buriNative$bind rho name v)
     (Call f (Var name::args)) st =
   buriEffectContract$many (SUC n) p op rho args
     (\vs. buriEffectContract$apply (SUC n) p op f (v::vs)) st``),
 ("apply_approximates", ``!n m p op name vs.
   n <= m ==>
   approximates (buriEffectContract$apply n p op name vs)
                (buriEffectContract$apply m p op name vs)``),
 ("tail_approximates", ``!n m p op rho f args v.
   n <= m ==>
   approximates
     (buriEffectContract$many n p op rho args
       (\vs. buriEffectContract$apply n p op f (v::vs)))
     (buriEffectContract$many m p op rho args
       (\vs. buriEffectContract$apply m p op f (v::vs)))``),
("lift_argument_forward",
  ``!n p op rho name f a args.
    fresh name args ==> approximates
      (eval_with (SUC (SUC n)) p op rho (Call f (a::args)))
      (eval_with (SUC (SUC (SUC n))) p op rho (Let name a (Call f (Var name::args))))``),
 ("lift_argument_backward",
  ``!n p op rho name f a args.
    fresh name args ==> approximates
      (eval_with (SUC (SUC (SUC n))) p op rho (Let name a (Call f (Var name::args))))
      (eval_with (SUC (SUC (SUC n))) p op rho (Call f (a::args)))``),
 ("fresh_let_observational_equivalence",
  ``!p op rho name f a args st out.
    fresh name args ==>
    (observes p op rho (Call f (a::args)) st out <=>
     observes p op rho (Let name a (Call f (Var name::args))) st out)``),
 ("fresh_let_noncompletion_equivalence",
  ``!p op rho name f a args st.
    fresh name args ==>
    (never_completes p op rho (Call f (a::args)) st <=>
     never_completes p op rho (Let name a (Call f (Var name::args))) st)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    null (type_vars_in_term tm)
 then print ("BURI_GOAL CallRefinement.CallRefinement." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CallRefinement.CallRefinement." goals;
val _ = export_theory();
