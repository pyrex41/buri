open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory buriNativeSimulationTheory;
val _ = new_theory "buriNativeComposition";

Definition executes_def:
 executes p rho e v = (?n. eval n p rho e = Returned v)
End
Definition runs_def:
 runs p name vs v = (?d.
   p name = SOME d /\ LENGTH (params d) = LENGTH vs /\
   executes p (arguments (params d) vs) (body d) v)
End

val goals = [
 ("many_no_failure_return", ``!n p rho es v.
   many n p rho es <> ArgumentFailure (Returned v)``),
 ("eval_monotone", ``!n p rho e v.
   eval n p rho e = Returned v ==> !m. n <= m ==> eval m p rho e = Returned v``),
 ("literal", ``!p rho v. executes p rho (Lit v) v``),
 ("variable", ``!p rho s v. rho s = SOME v ==> executes p rho (Var s) v``),
 ("branch", ``!p rho c a b flag v.
   executes p rho c (Boolean flag) ==> executes p rho (if flag then a else b) v ==>
   executes p rho (If c a b) v``),
 ("binding", ``!p rho s a b x v.
   executes p rho a x ==> executes p (bind rho s x) b v ==>
   executes p rho (Let s a b) v``),
 ("conjunction", ``!p rho a b flag v.
   executes p rho a (Boolean flag) ==>
   (if flag then executes p rho b v else v = Boolean F) ==> executes p rho (And a b) v``),
 ("many_monotone", ``!n p rho es vs.
   many n p rho es = Values vs ==> !m. n <= m ==> many m p rho es = Values vs``),
 ("arguments_execute", ``!p rho es vs.
   LIST_REL (executes p rho) es vs ==> ?n. many n p rho es = Values vs``),
 ("call", ``!p rho name es vs v.
   LIST_REL (executes p rho) es vs ==> runs p name vs v ==> executes p rho (Call name es) v``),
 ("primitive_call", ``!p rho name es vs v.
   LIST_REL (executes p rho) es vs ==> p name = NONE ==> external name vs = Returned v ==>
   executes p rho (Call name es) v``),
 ("runs_run", ``!ds name vs v.
   runs (lookup ds) name vs v ==> ?n. run n ds name vs = Returned v``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeComposition.NativeComposition." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeComposition.NativeComposition." goals;
val _ = export_theory();
