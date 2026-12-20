open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriPortReaderTheory buriPrims2SourcesTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriSchemeWrappersTheory buriNativeTheory;
val _ = new_theory "buriSchemeIntern";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P", "nm", "admission_of", "program", "op", "body", "bs"];
val _ = List.app (ignore o hide) ["admission_of","model_op"];

Definition nm_def:
 nm = buriNative$Var "name"
End

Definition bool_tests_def:
 bool_tests rest =
   buriNative$If (buriNative$Call "equal?" [nm;buriNative$Lit (buriNative$Text "true")])
     (buriNative$Lit (buriNative$Boolean T))
     (buriNative$If (buriNative$Call "equal?" [nm;buriNative$Lit (buriNative$Text "false")])
       (buriNative$Lit (buriNative$Boolean F)) rest)
End

Definition numeric_branch_def:
 numeric_branch =
   buriNative$And (buriNative$Call ">" [buriNative$Call "string-length" [nm];buriNative$Lit (buriNative$Integer 1)])
     (buriNative$And (buriNative$Call "char-numeric?"
       [buriNative$Call "string-ref" [nm;buriNative$Lit (buriNative$Integer 0)]])
       (buriNative$Call "string->number" [nm]))
End

Definition stock_body_def:
 stock_body = bool_tests (buriNative$Or numeric_branch (buriNative$Call "string->symbol" [nm]))
End

Definition patched_body_def:
 patched_body = bool_tests (buriNative$Call "string->symbol" [nm])
End

Definition admission_of_def:
 admission_of src =
   (case buriPortReader$read F src of SOME [d] => buriSchemeWrappers$definition_of d | _ => NONE)
End

Definition first_digit_def:
 first_digit s = (case s of c::r => buriPortReader$digit c | [] => F)
End

Definition chez_intern_ops_def:
 chez_intern_ops op =
   ((!s t. buriSchemeWrappers$yields op "equal?" [buriNative$Text s;buriNative$Text t]
             (buriNative$Boolean (s = t))) /\
    (!s. buriSchemeWrappers$yields op "string->symbol" [buriNative$Text s] (buriNative$Symbol s)) /\
    (!s. buriSchemeWrappers$yields op "string-length" [buriNative$Text s] (buriNative$Integer (&(LENGTH s)))) /\
    (!x y. buriSchemeWrappers$yields op ">" [buriNative$Integer x;buriNative$Integer y]
             (buriNative$Boolean (x > y))) /\
    (!c s. buriSchemeWrappers$yields op "string-ref" [buriNative$Text (c::s);buriNative$Integer 0]
             (buriNative$Character c)) /\
    (!c. buriSchemeWrappers$yields op "char-numeric?" [buriNative$Character c]
           (buriNative$Boolean (buriPortReader$digit c))) /\
    (!s. ?r. buriSchemeWrappers$yields op "string->number" [buriNative$Text s] r /\
             (r = buriNative$Boolean F \/ buriNative$numeric r = T)))
End

Definition Pn_def:
 Pn = (\(name:string). (NONE:buriNative$definition option))
End

Definition rho_def:
 rho s = buriNative$arguments ["name"] [buriNative$Text s]
End

Definition patched_answer_def:
 patched_answer s =
   if s = "true" then buriNative$Boolean T else
   if s = "false" then buriNative$Boolean F else buriNative$Symbol s
End

Definition long_digit_led_def:
 long_digit_led s = ((&(LENGTH s):int) > 1 /\ first_digit s)
End

Definition model_op_def:
 model_op f vs st =
   buriObserverEffects$Out
     (case (f,vs) of
        ("equal?",[buriNative$Text s;buriNative$Text t]) => buriNative$Returned (buriNative$Boolean (s = t))
      | ("string->symbol",[buriNative$Text s]) => buriNative$Returned (buriNative$Symbol s)
      | ("string-length",[buriNative$Text s]) => buriNative$Returned (buriNative$Integer (&(LENGTH s)))
      | (">",[buriNative$Integer x;buriNative$Integer y]) => buriNative$Returned (buriNative$Boolean (x > y))
      | ("string-ref",[buriNative$Text (c::rest);buriNative$Integer i]) =>
          (if i = 0 then buriNative$Returned (buriNative$Character c) else buriNative$Unsupported)
      | ("char-numeric?",[buriNative$Character c]) =>
          buriNative$Returned (buriNative$Boolean (buriPortReader$digit c))
      | ("string->number",[buriNative$Text s]) =>
          buriNative$Returned (if s = "12" then buriNative$Integer 12 else buriNative$Boolean F)
      | _ => buriNative$Unsupported) st []
End

val goals = [
("intern_admitted", ``
    admission_of buriPrims2Sources$stock_intern_source = SOME ("kl:intern",Def ["name"] stock_body) /\
    admission_of buriPrims2Sources$patched_intern_source = SOME ("kl:intern",Def ["name"] patched_body)``),
 ("or_pure", ``!m p op rho a b st v.
    eval_with m p op rho a st = Out (Returned v) st [] ==>
    eval_with (SUC m) p op rho (buriNative$Or a b) st =
      (case v of Boolean F => eval_with m p op rho b st | _ => Out (Returned v) st [])``),
 ("name_step", ``!op m s st.
    eval_with (SUC m) Pn op (rho s) nm st = Out (Returned (Text s)) st []``),
 ("eq_step", ``!op. chez_intern_ops op ==> !m s t st.
    eval_with (SUC (SUC m)) Pn op (rho s) (Call "equal?" [nm;Lit (Text t)]) st =
    Out (Returned (Boolean (s = t))) st []``),
 ("sym_step", ``!op. chez_intern_ops op ==> !m s st.
    eval_with (SUC (SUC m)) Pn op (rho s) (Call "string->symbol" [nm]) st =
    Out (Returned (Symbol s)) st []``),
 ("tests_step", ``!op. chez_intern_ops op ==> !m s st rest.
    eval_with (SUC (SUC (SUC (SUC m)))) Pn op (rho s) (bool_tests rest) st =
    (if s = "true" then Out (Returned (Boolean T)) st []
     else if s = "false" then Out (Returned (Boolean F)) st []
     else eval_with (SUC (SUC m)) Pn op (rho s) rest st)``),
 ("patched_intern_body", ``!op. chez_intern_ops op ==> !s st n. n >= 6 ==>
    eval_with n Pn op (rho s) patched_body st = Out (Returned (patched_answer s)) st []``),
 ("patched_intern_symbol", ``!op. chez_intern_ops op ==> !s st n. n >= 6 ==>
    s <> "true" ==> s <> "false" ==>
    eval_with n Pn op (rho s) patched_body st = Out (Returned (Symbol s)) st []``),
("patched_intern_refines_rule", ``!op. chez_intern_ops op ==> !s ks st n. n >= 6 ==>
    ?k v. buriKLPrimitives$rule_intern [buriKLValue$VStr (buriKLSyntax$of_string s)] ks = buriKLPrimitives$ret k ks /\
      buriSchemeWrappers$rep_s k v /\ buriObserverEffects$eval_with n Pn op (rho s) patched_body st = buriObserverEffects$Out (buriNative$Returned v) st []``),
 ("stock_intern_body", ``!op. chez_intern_ops op ==> !s st n. n >= 8 ==>
    ?r. buriSchemeWrappers$yields op "string->number" [buriNative$Text s] r /\ (r = buriNative$Boolean F \/ buriNative$numeric r = T) /\
    buriObserverEffects$eval_with n Pn op (rho s) stock_body st = buriObserverEffects$Out (buriNative$Returned
      (if s = "true" then buriNative$Boolean T else if s = "false" then buriNative$Boolean F
       else if long_digit_led s then (case r of buriNative$Boolean F => buriNative$Symbol s | _ => r) else buriNative$Symbol s)) st []``),
 ("rep_number_not_symbol", ``!k v. buriSchemeWrappers$rep_s k v ==> buriNative$numeric v = T ==> !x. k <> buriKLValue$VSym x``),
 ("stock_intern_digit_led", ``!op. chez_intern_ops op ==> !s r ks st n. n >= 8 ==>
    long_digit_led s = T ==> buriSchemeWrappers$yields op "string->number" [buriNative$Text s] r ==> buriNative$numeric r = T ==>
    buriObserverEffects$eval_with n Pn op (rho s) stock_body st = buriObserverEffects$Out (buriNative$Returned r) st [] /\
    buriKLPrimitives$rule_intern [buriKLValue$VStr (buriKLSyntax$of_string s)] ks =
      buriKLPrimitives$ret (buriKLValue$VSym (buriKLSyntax$of_string s)) ks /\
    !k. buriSchemeWrappers$rep_s k r ==> k <> buriKLValue$VSym (buriKLSyntax$of_string s)``),
 ("stock_intern_twelve", ``!op. chez_intern_ops op ==>
    buriSchemeWrappers$yields op "string->number" [buriNative$Text "12"] (buriNative$Integer 12) ==> !ks st n. n >= 8 ==>
    buriObserverEffects$eval_with n Pn op (rho "12") stock_body st = buriObserverEffects$Out (buriNative$Returned (buriNative$Integer 12)) st [] /\
    buriKLPrimitives$rule_intern [buriKLValue$VStr (buriKLSyntax$of_string "12")] ks =
      buriKLPrimitives$ret (buriKLValue$VSym (buriKLSyntax$of_string "12")) ks /\
    !k. buriSchemeWrappers$rep_s k (buriNative$Integer 12) ==> k <> buriKLValue$VSym (buriKLSyntax$of_string "12")``),
 ("stock_patched_agree", ``!op. chez_intern_ops op ==> !s st n. n >= 8 ==>
    long_digit_led s = F ==>
    buriObserverEffects$eval_with n Pn op (rho s) stock_body st = buriObserverEffects$eval_with n Pn op (rho s) patched_body st``),
 ("model_intern_ops", ``chez_intern_ops model_op /\ buriSchemeWrappers$yields model_op "string->number" [buriNative$Text "12"] (buriNative$Integer 12)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SchemeIntern.SchemeIntern." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SchemeIntern.SchemeIntern." goals;
val _ = export_theory();
