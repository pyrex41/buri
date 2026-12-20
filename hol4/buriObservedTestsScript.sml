open HolKernel Parse boolLib bossLib integerTheory intLib listTheory optionTheory stringTheory
     buriWireTheory buriEncoderTheory buriEncoderNamesTheory buriEncoderFrontendTheory buriObservedEncoderTheory;
val _ = new_theory "buriObservedTests";
Definition ns_def:
 ns xs = FOLDR FPair FNil xs
End
Definition rd_def:
 rd scope n = case observed_decode 30 n of
    SOME e => nresolve scope e | NONE => NONE
End
val goals = [
 ("observed_sequential_scope", ``rd [] (ns [FSym (ws "let*");
 ns [ns [FSym (ws "_scm.a");FNum 8];ns [FSym (ws "_scm.b");FSym (ws "_scm.a")]];FSym (ws "_scm.b")]) =
 SOME (ELet (ELit (ENumber 8)) (ELet (EVar 0) (EVar 0)))``),
 ("observed_shadow_scope", ``rd [ws "X"] (ns [FSym (ws "let");ns [ns [FSym (ws "X");FSym (ws "X")]];FSym (ws "X")]) = SOME (ELet (EVar 0) (EVar 0))``),
 ("observed_parallel_refused", ``observed_decode 30 (ns [FSym (ws "let");
 ns [ns [FSym (ws "X");FNum 8];ns [FSym (ws "Y");FSym (ws "X")]];FSym (ws "Y")]) = NONE``),
 ("observed_wrong_tail_binder", ``observed_decode 30 (ns [FSym (ws "let");
 ns [ns [FSym (ws "tmp");FSym (ws "X")]];ns [FSym (ws "substring");FSym (ws "tmp");FNum 1;ns [FSym (ws "string-length");FSym (ws "OTHER")]]]) = NONE``),
 ("observed_wrong_divisor", ``observed_decode 30 (ns [FSym (ws "kl:floor");ns [FSym (ws "non-rational-/");FSym (ws "X");FNum 3]]) = NONE``),
 ("observed_arbitrary_assert_refused", ``observed_decode 30 (ns [FSym (ws "kl:_scm.assert-boolean");FSym (ws "X")]) = NONE``),
 ("observed_unbound", ``rd [] (FSym (ws "_scm.missing")) = NONE``),
 ("observed_extra_record", ``observed_check_program 30 (ns [FNil;FNil;FNil;FNil]) = NONE``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ObservedTests." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ObservedTests." goals;
val _ = export_theory();
