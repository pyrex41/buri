open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory buriObserverEffectsTheory;
val _ = new_theory "buriEffectContract";

(* Specialize the observer's continuation traversal to the current evaluator. *)
Definition many_def:
 many fuel p operation rho es k =
   buriObserverEffects$many (eval_with fuel p operation rho) es k
End
Definition apply_def:
 apply fuel p operation name vs =
   case p name of
     SOME d => if LENGTH (params d) = LENGTH vs then
                 eval_with fuel p operation (arguments (params d) vs) (body d)
               else return_result Unsupported
   | NONE => operation name vs
End
Definition completed_def:
 completed out = (answer out <> Exhausted)
End
Definition approximates_def:
 approximates (a:computation) (b:computation) =
   !state out. a state = out ==> completed out ==> b state = out
End
Definition variables_def:
 (variables (Lit v) = []) /\
 (variables (Var s) = [s]) /\
 (variables (If c a b) = variables c ++ variables a ++ variables b) /\
 (variables (Let s a b) = variables a ++ variables b) /\
 (variables (And a b) = variables a ++ variables b) /\
 (variables (Or a b) = variables a ++ variables b) /\
 (variables (Call s es) = variables_list es) /\
 (variables_list [] = []) /\
 (variables_list (e::es) = variables e ++ variables_list es)
End
Definition compatible_def:
 compatible e (rho:env) (sigma:env) =
   !name. MEM name (variables e) ==> rho name = sigma name
End

val goals = [
 ("call_step", ``!fuel p operation rho name es state.
   eval_with (SUC fuel) p operation rho (Call name es) state =
   many fuel p operation rho es (apply fuel p operation name) state``),
 ("bind_result", ``!m k state.
   bind m k state =
   case m state of
     Out (Returned v) updated events =>
       (let out = k v updated in Out (answer out) (records out) (events ++ trace out))
   | out => out``),
 ("approximates_refl", ``!a. approximates a a``),
 ("bind_approximates", ``!a a' k k'.
   approximates a a' ==> (!v. approximates (k v) (k' v)) ==>
   approximates (bind a k) (bind a' k')``),
 ("many_approximates", ``!n m p operation rho.
   (!e. approximates (eval_with n p operation rho e) (eval_with m p operation rho e)) ==>
   !es k k'. (!vs. approximates (k vs) (k' vs)) ==>
   approximates (many n p operation rho es k) (many m p operation rho es k')``),
 ("eval_completed_monotone", ``!n p operation rho e state out.
   eval_with n p operation rho e state = out ==> completed out ==>
   !m. n <= m ==> eval_with m p operation rho e state = out``),
 ("bind_congruent", ``!m m' k k'.
   (!st. m st = m' st) ==> (!v st. k v st = k' v st) ==>
   !st. bind m k st = bind m' k' st``),
 ("many_congruent", ``!fuel p operation rho sigma es.
   (!e. MEM e es ==> !st.
     eval_with fuel p operation rho e st = eval_with fuel p operation sigma e st) ==>
   !k st. many fuel p operation rho es k st = many fuel p operation sigma es k st``),
 ("environment_congruence", ``!fuel p operation rho sigma e.
   compatible e rho sigma ==> !st.
   eval_with fuel p operation rho e st = eval_with fuel p operation sigma e st``),
 ("fresh_binding_preserves_effects", ``!fuel p operation rho e name v st.
   ~MEM name (variables e) ==>
   eval_with fuel p operation (buriNative$bind rho name v) e st =
   eval_with fuel p operation rho e st``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EffectContract.EffectContract." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EffectContract.EffectContract." goals;
val _ = export_theory();
