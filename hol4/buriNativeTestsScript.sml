open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriNativeTheory buriNativeRuntimeTheory;
val _ = new_theory "buriNativeTests";

Definition no_program_def:
 (no_program:program) = (\x. NONE)
End
Definition no_environment_def:
 (no_environment:env) = (\x. NONE)
End
Definition failure_def:
 failure owner = Call "error" [Lit (Symbol owner); Lit (Text "failed")]
End

val goals = [
 ("left_error_first",
  ``eval 20 no_program no_environment
    (Call "cons" [failure "left";failure "right"]) = Raised (Symbol "left") (Text "failed")``),
 ("machine_left_error_first",
  ``execute 50 no_program
    (Enter no_environment (Call "cons" [failure "left";failure "right"]),[]) =
    Raised (Symbol "left") (Text "failed")``),
 ("exhaustion_is_distinct",
  ``eval 0 no_program no_environment (failure "left") = Exhausted``),
 ("unknown_is_distinct",
  ``eval 10 no_program no_environment (Var "missing") = Unsupported``),
 ("scheme_zero_is_true",
  ``eval 10 no_program no_environment
    (If (Lit (Integer 0)) (Lit (Text "yes")) (Lit (Text "no"))) = Returned (Text "yes")``),
 ("false_short_circuits",
  ``eval 10 no_program no_environment
    (And (Lit (Boolean F)) (failure "unreachable")) = Returned (Boolean F)``),
 ("true_short_circuits",
  ``eval 10 no_program no_environment
    (Or (Lit (Integer 0)) (failure "unreachable")) = Returned (Integer 0)``),
 ("malformed_parallel_let_rejected",
  ``decode 20
    (L [Symbol "let";L [L [Symbol "x";Integer 1];L [Symbol "y";Integer 2]];Symbol "x"]) = NONE``),
 ("sequential_shadowing",
  ``(case decode 20 (L [Symbol "let*";
    L [L [Symbol "x";Integer 1];L [Symbol "x";L [Symbol "+";Symbol "x";Integer 1]]];Symbol "x"]) of
      SOME e => eval 20 no_program no_environment e | _ => Unsupported) = Returned (Integer 2)``),
 ("native_boolean_not_a_symbol",
  ``eval 10 no_program no_environment (Var "false") = Unsupported /\
    eval 10 no_program no_environment (Lit (Boolean F)) = Returned (Boolean F)``),
 ("dynamic_evaluation_unavailable",
  ``eval 10 no_program no_environment
    (Call "eval" [Lit (Symbol "some-global")]) = Unsupported``),
 ("fault_cannot_forge_success",
  ``execute 10 no_program
    (Fault (Returned (Integer 1)),[]) = Unsupported``),
 ("and_keeps_last_value",
  ``(case decode 20 (L [Symbol "and";Integer 1;Integer 2]) of
      SOME e => eval 20 no_program no_environment e | _ => Unsupported) = Returned (Integer 2)``),
 ("and_single_value",
  ``decode 20 (L [Symbol "and";Integer 7]) = SOME (Lit (Integer 7))``),
 ("and_empty_identity",
  ``decode 20 (L [Symbol "and"]) = SOME (Lit (Boolean T))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeTests." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeTests." goals;
val _ = export_theory();
