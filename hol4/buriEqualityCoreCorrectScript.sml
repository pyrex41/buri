open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory pairTheory buriEqualityTheory buriNativeTheory
     buriNativeHelpersTheory buriNativeCompositionTheory buriNativeRuntimeTheory
     buriEqualityCoreInputTheory;
val _ = new_theory "buriEqualityCoreCorrect";

Definition helpers_def:
 helpers = FILTER (\d. FST d = "kl:=") buriNativeHelpers$helpers
End
Definition program_def:
 program = equality_core_program ++ helpers
End
Definition P_def:
 P = buriNative$lookup program
End
Definition term_def:
 (term (EVar n) = L [Symbol "var"; Integer (&n)]) /\
 (term (EConst n) = L [Symbol "const"; Integer (&n)]) /\
 (term (EApp a b) = L [Symbol "app"; term a; term b])
End
Definition certificate_def:
 (certificate (Refl a) = L [Symbol "refl"; term a]) /\
 (certificate (Sym p) = L [Symbol "sym"; certificate p]) /\
 (certificate (Trans p q) = L [Symbol "trans"; certificate p; certificate q]) /\
 (certificate (Cong p q) = L [Symbol "cong"; certificate p; certificate q]) /\
 (certificate (Instance n sigma) = L [Symbol "instance"; Integer (&n); L (MAP term sigma)])
End
Definition result_value_def:
 (result_value (SOME (a,b)) = L [Symbol "some"; L [term a; term b]]) /\
 (result_value NONE = Symbol "none")
End
Definition flip_def:
 flip (r:(eterm # eterm) option) = case r of SOME (a,b) => SOME (b,a) | NONE => NONE
End
Definition join_def:
 join r s = case (r,s) of
   (SOME (a,b),SOME (c,d)) => if term_eq_dec b c then SOME (a,d) else NONE
 | _ => NONE
End
Definition congruence_def:
 congruence r s = case (r,s) of
   (SOME (a,b),SOME (c,d)) => SOME (EApp a c,EApp b d)
 | _ => NONE
End

Definition references_def:
 (references (Lit v) = []) /\
 (references (Var x) = []) /\
 (references (If c a b) = references c ++ references a ++ references b) /\
 (references (Let x a b) = references a ++ references b) /\
 (references (And a b) = references a ++ references b) /\
 (references (Or a b) = references a ++ references b) /\
 (references (Call name args) = name::references_list args) /\
 (references_list [] = []) /\
 (references_list (e::es) = references e ++ references_list es)
End
Definition allowed_calls_def:
 allowed_calls = ["pair?";"eq?";"car";"cdr";"null?";"list";"cons";
   "kl:buri.eq2-derive";"kl:buri.eq2-sym";"kl:buri.eq2-trans";"kl:buri.eq2-cong";"kl:="]
End
Definition actual_references_def:
 actual_references = FLAT (MAP (\d. references (body (SND d))) equality_core_program)
End

val goals = [
 ("same_term_iff", ``!a b. (same (term a) (term b) = T) <=> (a = b)``),
 ("same_term_decision", ``!a b. same (term a) (term b) = if term_eq_dec a b then T else F``),
 ("captured_sym", ``!r. runs P "kl:buri.eq2-sym" [result_value r] (result_value (flip r))``),
 ("captured_congruence", ``!r s. runs P "kl:buri.eq2-cong"
    [result_value r; result_value s] (result_value (congruence r s))``),
 ("captured_transitivity", ``!r s. runs P "kl:buri.eq2-trans"
    [result_value r; result_value s] (result_value (join r s))``),
 ("captured_checker", ``!p. runs P "kl:buri.eq2-derive" [certificate p] (result_value (check [] p))``),
 ("checker_machine", ``!p. ?steps. buriNativeRuntime$invoke steps program "kl:buri.eq2-derive"
    [certificate p] = Returned (result_value (check [] p))``),
 ("term_injective", ``!a b. term a = term b ==> a = b``),
 ("result_injective", ``!r a b. result_value r = result_value (SOME (a,b)) ==> r = SOME (a,b)``),
 ("machine_acceptance_matches_checker", ``!steps p a b.
    buriNativeRuntime$invoke steps program "kl:buri.eq2-derive" [certificate p] =
    Returned (result_value (SOME (a,b))) ==> check [] p = SOME (a,b)``),
 ("actual_checker_sound", ``!(cs:num -> 'a) (ap:'a -> 'a -> 'a) steps p a b.
    buriNativeRuntime$invoke steps program "kl:buri.eq2-derive" [certificate p] =
    Returned (result_value (SOME (a,b))) ==>
    !rho. denote cs ap rho a = denote cs ap rho b``),
 ("captured_dependency_closure", ``EVERY (\name. EXISTS (\s. name = s) allowed_calls)
    actual_references = T``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "actual_checker_sound" then 1 else 0)
 then print ("BURI_GOAL EqualityCoreCorrect.EqualityCoreCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityCoreCorrect.EqualityCoreCorrect." goals;
val _ = export_theory();
