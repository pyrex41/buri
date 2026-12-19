open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     optionTheory stringTheory buriWireTheory buriNativeArithmeticTheory
     buriResolveTheory buriNormalizeTheory buriNativeValidationTheory;
val _ = new_theory "buriWireTests";
(* These are ground example statements only. *)
val examples = [
 ("nil_roundtrip", ``decode_text (ws "00") = SOME DNil``),
 ("truncated_prefix", ``decode [F] = NONE``),
 ("trailing_data", ``decode [F;F;T] = NONE``),
 ("invalid_text_digit", ``decode_text (ws "002") = NONE``),
 ("incomplete_octet", ``decode [F;T;F;T;T] = NONE``),
 ("atom_tags_distinct", ``capture (Atom T (ws "1")) <> capture (Atom F (ws "1"))``),
 ("malformed_integer", ``parse_integer (ws "12x") = NONE``),
 ("empty_integer", ``parse_integer (ws "") = NONE``),
 ("incomplete_negative", ``parse_integer (ws "-") = NONE``),
 ("negative_integer", ``parse_integer (ws "-17") = SOME (-17)``),
 ("large_integer", ``parse_integer (ws "9223372036854775808") = SOME 9223372036854775808``),
 ("duplicate_inputs", ``unique_names [ws "x";ws "x"] = F``),
 ("unbound_names", ``agrees [] (Name (ws "x")) (Name (ws "x")) = F``),
 ("wrong_operator", ``agrees [ws "x";ws "y"]
   (Plus (Name (ws "x")) (Name (ws "y"))) (Times (Name (ws "x")) (Name (ws "y"))) = F``),
 ("alpha_renaming_and_let", ``agrees [ws "x";ws "y"]
   (Plus (Times (Name (ws "x")) (RNum 3)) (Name (ws "y")))
   (RLet (ws "temporary") (Times (Name (ws "x")) (RNum 3))
     (Plus (Name (ws "temporary")) (Name (ws "y")))) = T``),
 ("wrong_shadow_capture", ``agrees [ws "x";ws "y"]
   (RLet (ws "x") (Plus (Name (ws "x")) (RNum 1)) (Minus (Name (ws "x")) (Name (ws "y"))))
   (RLet (ws "z") (Plus (Name (ws "x")) (RNum 1)) (Minus (Name (ws "x")) (Name (ws "y")))) = F``),
 ("sequential_shadowing", ``agrees [ws "x"]
   (RLet (ws "x") (Plus (Name (ws "x")) (RNum 1))
     (RLet (ws "x") (Times (Name (ws "x")) (RNum 2)) (Name (ws "x"))))
   (Times (Plus (Name (ws "x")) (RNum 1)) (RNum 2)) = T``),
 ("source_let_binds_after_rhs", ``resolve [ws "x"]
   (RLet (ws "x") (Name (ws "x")) (Name (ws "x"))) = SOME (KLet (KVar 0) (KVar 0))``),
 ("reject_host_code", ``decode_expr 10 KLambda
   (Cons (Atom F (ws "eval-kl")) (Cons (Atom T (ws "1")) DNil)) = NONE``),
 ("reject_mutation", ``decode_expr 10 KLambda
   (Cons (Atom F (ws "set")) (Cons (Atom F (ws "x")) (Cons (Atom T (ws "1")) DNil))) = NONE``),
 ("insufficient_decode_budget", ``decode_expr 0 KLambda (Atom T (ws "1")) = NONE``),
 ("wrong_profile", ``capture_records (Cons (Atom F (ws "another-profile")) (Cons DNil DNil)) = NONE``),
 ("symbol_integer_confusion", ``decode_expr 10 KLambda (Atom F (ws "17")) = NONE``),
 ("boolean_variable_confusion", ``decode_expr 10 KLambda (Atom F (ws "true")) = NONE``),
 ("reserved_scope", ``decode_scope (Cons (Atom F (ws "true")) DNil) = NONE``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL WireTests." ^ id ^ " UNKNOWN\n")
  else raise Fail id) examples
val _ = buriTerm.emit "WireTests." examples;
val _ = export_theory();
