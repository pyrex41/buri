open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriNativeHelpersTheory
     buriEqualityInductionOracleTheory buriEqualityInductionModelTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionEquationsInputTheory
     buriEqualityInductionTheoryInputTheory buriEqualityInductionKernelInputTheory
     buriNativeTheory buriEqualityInductionSpecsTheory buriEqualityInductionKernelTheory;
val _ = new_theory "buriEqualityInductionSamples";
val _ = numLib.prefer_num();

Definition references_def:
 (references (Lit _) = []) /\
 (references (Var _) = []) /\
 (references (If c a b) = references c ++ references a ++ references b) /\
 (references (Let _ a b) = references a ++ references b) /\
 (references (And a b) = references a ++ references b) /\
 (references (Or a b) = references a ++ references b) /\
 (references (Call name args) = name :: references_args args) /\
 (references_args [] = []) /\
 (references_args (e::es) = references e ++ references_args es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e | INR es => expr1_size es)` >>
 simp [DB.fetch "buriNative" "expr_size_def"]
End

Definition reach_def:
 (reach 0 seen todo = seen) /\
 (reach (SUC n) seen [] = seen) /\
 (reach (SUC n) seen (x::rest) =
    if MEM x seen then reach n seen rest else
    let next = case buriNative$lookup buriEqualityInductionSpecs$program x of
                 SOME d => references (body d) | NONE => []
    in reach n (x::seen) (rest ++ next))
End

Definition kernel_reach_def:
 kernel_reach = reach 2000 [] ["kl:buri.check-bundle"]
End

Definition search_def:
 search = ["kl:buri.normalize";"kl:buri.norm";"kl:buri.match";"kl:buri.reduce";"kl:buri.bind";
 "kl:buri.matches";"kl:buri.reduce-match";"kl:eval";"eval";"kl:eval-kl";"kl:load";"kl:read-file"]
End

Definition primitives_def:
 primitives = ["cons";"list";"car";"cdr";"pair?";"null?";"eq?";"eqv?";"equal?";"number?";
 "integer?";"exact?";"boolean?";"symbol?";"symbol->string";"number->string";"-";">=";"string";"string-ref";
 "substring";"string-length";"error";"kl:shen.f-error";"guard";"Z5963";"else"]
End

Definition th_def:
 th name ctx l r proof = L [sym "theorem";sym name;ctx;l;r;proof]
End

Definition step_def:
 step path dir ref sub = L [sym "rewrite";path;sym dir;ref;sub]
End

Definition nadd_zero_bundle_def:
 nadd_zero_bundle = L [th "t1" (L [L [sym "y";sym "nat"]]) (ap "nadd" [ap "zero" [];v "y"]) (v "y")
 (L [sym "direct";L [step Nil "forward" (L [sym "definition";sym "nadd-zero"]) (L [L [sym "y";v "y"]])]])]
End

Definition injected_rule_bundle_def:
 injected_rule_bundle = L [th "bad" (L [L [sym "x";sym "nat"]]) (v "x") (ap "succ" [v "x"])
 (L [sym "direct";L [step Nil "forward" (L [sym "definition";sym "trust-me"]) Nil]])]
End

Definition forged_label_bundle_def:
 forged_label_bundle = L [accepted (L [L [sym "bad";Nil;ap "zero" [];ap "succ" [ap "zero" []]]])]
End

Definition ill_sorted_bundle_def:
 ill_sorted_bundle = L [th "bad" Nil (ap "zero" []) (ap "halt" []) (L [sym "direct";Nil])]
End

Definition captured_def:
 captured b = buriNative$run 20000 buriEqualityInductionSpecs$program "kl:buri.bundle-h" [b;Nil;Integer 10]
End

val goals = [
("acceptance_excludes_search", ``
   EVERY (\n. ~EXISTS (\m. n = m) search) kernel_reach = T``),
 ("acceptance_reaches_drivers", ``
   EVERY (\n. EXISTS (\m. n = m) kernel_reach)
    ["kl:buri.bundle-h";"kl:buri.check-theorem";"kl:buri.check-cases";
     "kl:buri.check-case-bound";"kl:buri.check-steps";"kl:buri.instantiate";
     "kl:buri.replace";"kl:buri.sort";"kl:buri.substitution?";
     "kl:buri.rules";"kl:buri.theory"] = T``),
 ("acceptance_closed", ``
   EVERY (\n. EXISTS (\m. n = m) buriEqualityInductionSpecs$names \/
              EXISTS (\m. n = m) primitives) kernel_reach = T``),
 ("sample_accepted", ``
   captured nadd_zero_bundle =
    Returned (accepted (L [L [sym "t1"; L [L [sym "y";sym "nat"]];
                              ap "nadd" [ap "zero" [];v "y"];v "y"]]))``),
("sample_injected_rule", ``captured injected_rule_bundle =
   Returned (rejected "invalid-rule-instance")``),
 ("sample_forged_label", ``captured forged_label_bundle =
   Returned (rejected "malformed-bundle")``),
 ("sample_ill_sorted", ``captured ill_sorted_bundle =
   Returned (rejected "ill-sorted-theorem")``),
 ("samples_agree", ``EVERY
   (\b. case captured b of
      Returned resultValue => buriNative$same resultValue (r_bundle b Nil (10:int))
    | _ => F)
   [nadd_zero_bundle;injected_rule_bundle;forged_label_bundle;ill_sorted_bundle] = T``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionSamples.EqualityInductionSamples." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionSamples.EqualityInductionSamples." goals;
val _ = export_theory();
