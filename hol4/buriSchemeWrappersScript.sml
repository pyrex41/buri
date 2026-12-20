open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriCLLoweringTheory buriPortReaderTheory buriPrimitiveSourcesTheory buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriObserverEffectsTheory buriNativeTheory;
val _ = new_theory "buriSchemeWrappers";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["bs","P","program","admission","data","is_text","is_pair","bound","model_op","admission_of","rho1","rho2","SL","Sy","datum","yield","op"];
Definition digits_val_def:
 (digits_val [] (acc:int) = SOME acc) /\
 (digits_val (c::r) acc = if buriPortReader$digit c then
    digits_val r (acc * 10 + &(ORD c - 48)) else NONE)
End

Definition zparse_def:
 (zparse [] = NONE) /\
 (zparse (c::r) = if c = #"-" then OPTION_MAP (\z. -z) (digits_val r 0)
                   else digits_val (c::r) 0)
End

Definition datum_def:
 (datum buriCLLowering$VNil = SOME buriNative$Nil) /\
 (datum (buriCLLowering$VSym s) =
   SOME (if s = "#t" then buriNative$Boolean T else
         if s = "#f" then buriNative$Boolean F else buriNative$Symbol s)) /\
 (datum (buriCLLowering$VStr s) = SOME (buriNative$Text s)) /\
 (datum (buriCLLowering$VNum s) = OPTION_MAP buriNative$Integer (zparse s)) /\
 (datum (buriCLLowering$VCons a b) =
   case (datum a,datum b) of (SOME x,SOME y) => SOME (buriNative$Pair x y) | _ => NONE) /\
 (datum (buriCLLowering$VObj _) = NONE)
End

Definition unsupported_head_def:
 unsupported_head h = MEM h
   ["define";"define-syntax";"do";"lambda";"set!";"case";"guard";"let*";"letrec";"begin";"when";"unless"]
End

Definition wrapper_many_def:
 (wrapper_many (read:buriCLLowering$sv -> buriNative$expr option) [] = SOME []) /\
 (wrapper_many read (x::xs) =
   case (read x,wrapper_many read xs) of
     (SOME e,SOME es) => SOME (e::es) | _ => NONE)
End

Definition wrapper_conj_def:
 (wrapper_conj unit mk [] = buriNative$Lit (buriNative$Boolean unit)) /\
 (wrapper_conj unit mk (e::es) =
   if es = [] then e else mk e (wrapper_conj unit mk es))
End

Definition wrapper_clauses_def:
 (wrapper_clauses read [] = NONE) /\
 (wrapper_clauses read (c::cs) =
   case buriPortReader$to_list c of
     SOME [buriCLLowering$VSym "else";b] => (if cs = [] then read b else NONE)
   | SOME [t;b] => (case (read t,read b,wrapper_clauses read cs) of
       (SOME test,SOME yes,SOME rest) => SOME (buriNative$If test yes rest)
     | _ => NONE)
   | _ => NONE)
End

Definition wrapper_step_def:
 wrapper_step read d =
   case d of
     buriCLLowering$VSym s =>
       SOME (if s = "#t" then buriNative$Lit (buriNative$Boolean T)
             else if s = "#f" then buriNative$Lit (buriNative$Boolean F)
             else buriNative$Var s)
   | buriCLLowering$VStr s => SOME (buriNative$Lit (buriNative$Text s))
   | buriCLLowering$VNum s => OPTION_MAP (\z. buriNative$Lit (buriNative$Integer z)) (zparse s)
   | buriCLLowering$VCons (buriCLLowering$VSym h) args =>
     (case buriPortReader$to_list args of
        NONE => NONE
      | SOME xs =>
        if h = "quote" then
          (case xs of [x] => OPTION_MAP buriNative$Lit (datum x) | _ => NONE)
        else if h = "if" then
          (case xs of [c;a;b] =>
            (case (read c,read a,read b) of
               (SOME test,SOME yes,SOME no) => SOME (buriNative$If test yes no)
             | _ => NONE)
           | _ => NONE)
        else if h = "cond" then wrapper_clauses read xs
        else if h = "and" then OPTION_MAP (wrapper_conj T buriNative$And) (wrapper_many read xs)
        else if h = "or" then OPTION_MAP (wrapper_conj F buriNative$Or) (wrapper_many read xs)
        else if h = "let" then
          (case xs of [bs;bod] =>
            (case buriPortReader$to_list bs of SOME [b] =>
              (case buriPortReader$to_list b of SOME [buriCLLowering$VSym x;a] =>
                (case (read a,read bod) of
                   (SOME rhs,SOME rest) => SOME (buriNative$Let x rhs rest)
                 | _ => NONE)
               | _ => NONE)
             | _ => NONE)
           | _ => NONE)
        else if h = "raise-error" then OPTION_MAP (buriNative$Call "error") (wrapper_many read xs)
        else if unsupported_head h then NONE
        else OPTION_MAP (buriNative$Call h) (wrapper_many read xs))
   | _ => NONE
End

Definition expr_of_def:
 (expr_of 0 = (\d. NONE)) /\
 (expr_of (SUC n) = wrapper_step (expr_of n))
End

Definition definition_of_def:
 definition_of d =
   case buriPortReader$to_list d of
     SOME [buriCLLowering$VSym "define";hdr;bod] =>
       (case buriPortReader$to_list hdr of
          SOME (buriCLLowering$VSym f::ps) =>
            (let ps' = MAP (\p. case p of buriCLLowering$VSym x => SOME x | _ => NONE) ps in
             if EVERY IS_SOME ps' then
               (case expr_of 40 bod of
                  SOME e => SOME (f,buriNative$Def (MAP (\opt. case opt of SOME x => x | NONE => "") ps') e)
                | NONE => NONE)
             else NONE)
        | _ => NONE)
   | _ => NONE
End

Definition SL_def:
 SL = FOLDR buriCLLowering$VCons buriCLLowering$VNil
End

Definition Sy_def:
 Sy = buriCLLowering$VSym
End

Definition expected_raise_error_def:
 expected_raise_error = SL [Sy "define-syntax"; Sy "raise-error";
 SL [Sy "syntax-rules"; buriCLLowering$VNil;
    SL [SL [Sy "_"; Sy "location"; Sy "message"; Sy "obj"; Sy "..."];
       SL [Sy "error"; Sy "location"; Sy "message"; Sy "obj"; Sy "..."]]]]
End

Definition assert_boolean_def_def:
 assert_boolean_def = buriNative$Def ["value"]
 (buriNative$If (buriNative$Call "boolean?" [buriNative$Var "value"]) (buriNative$Var "value")
  (buriNative$Call "error" [buriNative$Lit (buriNative$Symbol "_scm.assert-boolean");
                 buriNative$Lit (buriNative$Text "expected a boolean in if/and/or expression, got"); buriNative$Var "value"]))
End

Definition eq_body_def:
 eq_body =
 buriNative$If (buriNative$Call "eq?" [buriNative$Var "a"; buriNative$Var "b"]) (buriNative$Lit (buriNative$Boolean T))
 (buriNative$If (buriNative$Call "number?" [buriNative$Var "a"]) (buriNative$And (buriNative$Call "number?" [buriNative$Var "b"]) (buriNative$Call "=" [buriNative$Var "a"; buriNative$Var "b"]))
 (buriNative$If (buriNative$Call "pair?" [buriNative$Var "a"])
   (buriNative$And (buriNative$Call "pair?" [buriNative$Var "b"])
     (buriNative$And (buriNative$Call "kl:=" [buriNative$Call "car" [buriNative$Var "a"]; buriNative$Call "car" [buriNative$Var "b"]])
          (buriNative$Call "kl:=" [buriNative$Call "cdr" [buriNative$Var "a"]; buriNative$Call "cdr" [buriNative$Var "b"]])))
 (buriNative$If (buriNative$Call "string?" [buriNative$Var "a"]) (buriNative$And (buriNative$Call "string?" [buriNative$Var "b"]) (buriNative$Call "string=?" [buriNative$Var "a"; buriNative$Var "b"]))
 (buriNative$If (buriNative$Call "vector?" [buriNative$Var "a"]) (buriNative$And (buriNative$Call "vector?" [buriNative$Var "b"]) (buriNative$Call "vector=?" [buriNative$Var "a"; buriNative$Var "b"]))
   (buriNative$Lit (buriNative$Boolean F))))))
End

Definition eq_def_def:
 eq_def = buriNative$Def ["a"; "b"] eq_body
End

Definition program_def:
 program =
 [("kl:_scm.assert-boolean", assert_boolean_def); ("kl:=", eq_def)]
End

Definition admission_of_def:
 admission_of src =
   case buriPortReader$read F src of
     SOME [macro;ab;veq;eqd] =>
       ((case (definition_of ab,definition_of eqd) of
           (SOME x,SOME y) =>
             if buriCLLowering$sv_eqb macro expected_raise_error then SOME [x;y] else NONE
         | _ => NONE),
        (case definition_of veq of NONE => T | SOME _ => F))
   | _ => (NONE,F)
End

Definition admission_def:
 admission = admission_of buriPrimitiveSources$scheme_source
End

Definition P_def:
 P = buriNative$lookup buriSchemeWrappers$program
End

Definition yields_def:
 yields (op:string -> buriNative$value list -> computation) f vs r =
   (!st. op f vs st = buriObserverEffects$Out (buriNative$Returned r) st [])
End

Definition is_bool_def:
 is_bool v = (case v of buriNative$Boolean _ => T | _ => F)
End

Definition assert_message_def:
 assert_message = [buriNative$Symbol "_scm.assert-boolean";
                   buriNative$Text "expected a boolean in if/and/or expression, got"]
End

Definition chez_assert_ops_def:
 chez_assert_ops op =
   ((!v. yields op "boolean?" [v] (buriNative$Boolean (is_bool v))) /\
    (!args st. case buriObserverEffects$answer (op "error" args st) of
                 buriNative$Returned _ => F | _ => T))
End

Definition rho1_def:
 rho1 v = buriNative$arguments ["value"] [v]
End

val _ = numLib.prefer_num();

Definition data_def:
 (data buriNative$Nil = T) /\
 (data (buriNative$Symbol _) = T) /\
 (data (buriNative$Text _) = T) /\
 (data (buriNative$Integer _) = T) /\
 (data (buriNative$Boolean _) = T) /\
 (data (buriNative$Pair a b) = (data a /\ data b)) /\
 (data _ = F)
End

Definition atomic_identity_def:
 atomic_identity v = (case v of buriNative$Nil => T | buriNative$Symbol _ => T | buriNative$Boolean _ => T | _ => F)
End
Definition is_pair_def:
 is_pair v = (case v of buriNative$Pair _ _ => T | _ => F)
End
Definition is_text_def:
 is_text v = (case v of buriNative$Text _ => T | _ => F)
End

Definition chez_equality_ops_def:
 chez_equality_ops opr <=>
   (!a b st. data a = T ==> data b = T ==> ?r.
      opr "eq?" [a;b] st = buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean r)) st [] /\
      (r = T ==> buriNative$same a b = T) /\
      (atomic_identity a = T ==> buriNative$same a b = T ==> r = T)) /\
   (!a. data a = T ==> yields opr "number?" [a] (buriNative$Boolean (buriNative$numeric a))) /\
   (!x y. yields opr "=" [buriNative$Integer x;buriNative$Integer y] (buriNative$Boolean (x = y))) /\
   (!a. data a = T ==> yields opr "pair?" [a] (buriNative$Boolean (is_pair a))) /\
   (!a b. yields opr "car" [buriNative$Pair a b] a) /\
   (!a b. yields opr "cdr" [buriNative$Pair a b] b) /\
   (!a. data a = T ==> yields opr "string?" [a] (buriNative$Boolean (is_text a))) /\
   (!s t. yields opr "string=?" [buriNative$Text s;buriNative$Text t] (buriNative$Boolean (s = t))) /\
   (!a. data a = T ==> yields opr "vector?" [a] (buriNative$Boolean F))
End

Definition bound_def:
 (bound (buriNative$Pair a b) = 8 + MAX (bound a) (bound b)) /\
 (bound _ = 8)
End
Definition rho2_def:
 rho2 a b = buriNative$arguments ["a";"b"] [a;b]
End

Inductive rep_s:
 (!z. rep_s (buriKLValue$VNum (buriKLSyntax$NInt z)) (buriNative$Integer z)) /\
 (!s. rep_s (buriKLValue$VSym (buriKLSyntax$of_string s)) (buriNative$Symbol s)) /\
 (!s. rep_s (buriKLValue$VStr (buriKLSyntax$of_string s)) (buriNative$Text s)) /\
 (!b. rep_s (buriKLValue$VBool b) (buriNative$Boolean b)) /\
 rep_s buriKLValue$VNil buriNative$Nil /\
 (!a a' d d'. rep_s a a' /\ rep_s d d' ==> rep_s (buriKLValue$VCons a d) (buriNative$Pair a' d'))
End

Definition model_op_def:
 model_op f vs st =
   buriObserverEffects$Out (case (f,vs) of
      ("eq?",[a;b]) => buriNative$Returned (buriNative$Boolean (atomic_identity a /\ buriNative$same a b))
    | ("number?",[a]) => buriNative$Returned (buriNative$Boolean (buriNative$numeric a))
    | ("=",[buriNative$Integer x;buriNative$Integer y]) => buriNative$Returned (buriNative$Boolean (x = y))
    | ("pair?",[a]) => buriNative$Returned (buriNative$Boolean (is_pair a))
    | ("car",[buriNative$Pair a _]) => buriNative$Returned a
    | ("cdr",[buriNative$Pair _ b]) => buriNative$Returned b
    | ("string?",[a]) => buriNative$Returned (buriNative$Boolean (is_text a))
    | ("string=?",[buriNative$Text s;buriNative$Text t]) => buriNative$Returned (buriNative$Boolean (s = t))
    | ("vector?",[_]) => buriNative$Returned (buriNative$Boolean F)
    | ("boolean?",[a]) => buriNative$Returned (buriNative$Boolean (is_bool a))
    | ("error",owner::message::_) => buriNative$Raised owner message
    | _ => buriNative$Unsupported) st []
End

val goals = [
("scheme_wrappers_admitted", ``admission = (SOME program,T)``),
 ("out_eta", ``!res. buriObserverEffects$Out (buriObserverEffects$answer res)
   (buriObserverEffects$records res) ([] ++ buriObserverEffects$trace res) = res``),
 ("var_step", ``!m p op rho x v st. rho x = SOME v ==>
   buriObserverEffects$eval_with (SUC m) p op rho (buriNative$Var x) st =
   buriObserverEffects$Out (buriNative$Returned v) st []``),
 ("lit_step", ``!m p op rho v st.
   buriObserverEffects$eval_with (SUC m) p op rho (buriNative$Lit v) st =
   buriObserverEffects$Out (buriNative$Returned v) st []``),
("if_pure", ``!m p op rho c a b st v.
   eval_with m p op rho c st = Out (buriNative$Returned v) st [] ==>
   eval_with (SUC m) p op rho (buriNative$If c a b) st =
   eval_with m p op rho (case v of buriNative$Boolean F => b | _ => a) st``),
 ("and_pure", ``!m p op rho a b st v.
   eval_with m p op rho a st = Out (buriNative$Returned v) st [] ==>
   eval_with (SUC m) p op rho (buriNative$And a b) st =
   (case v of buriNative$Boolean F => Out (buriNative$Returned v) st []
            | _ => eval_with m p op rho b st)``),
 ("call1", ``!m p op rho f e v st.
   p f = NONE ==>
   eval_with m p op rho e st = Out (buriNative$Returned v) st [] ==>
   eval_with (SUC m) p op rho (buriNative$Call f [e]) st = op f [v] st``),
 ("call2", ``!m p op rho f e1 e2 v1 v2 st.
   p f = NONE ==>
   eval_with m p op rho e1 st = Out (buriNative$Returned v1) st [] ==>
   eval_with m p op rho e2 st = Out (buriNative$Returned v2) st [] ==>
   eval_with (SUC m) p op rho (buriNative$Call f [e1;e2]) st = op f [v1;v2] st``),
("call3", ``!m p op rho f e1 e2 e3 v1 v2 v3 st. p f = NONE ==>
    buriObserverEffects$eval_with m p op rho e1 st = Out (Returned v1) st [] ==>
    buriObserverEffects$eval_with m p op rho e2 st = Out (Returned v2) st [] ==>
    buriObserverEffects$eval_with m p op rho e3 st = Out (Returned v3) st [] ==>
    buriObserverEffects$eval_with (SUC m) p op rho (Call f [e1;e2;e3]) st = op f [v1;v2;v3] st``),
 ("call1_def", ``!m p op rho f e v st d. p f = SOME d ==> LENGTH (buriNative$params d) = 1 ==>
    buriObserverEffects$eval_with m p op rho e st = Out (Returned v) st [] ==>
    buriObserverEffects$eval_with (SUC m) p op rho (Call f [e]) st =
    buriObserverEffects$eval_with m p op (buriNative$arguments (buriNative$params d) [v]) (buriNative$body d) st``),
 ("call2_def", ``!m p op rho f e1 e2 v1 v2 st d. p f = SOME d ==> LENGTH (buriNative$params d) = 2 ==>
    buriObserverEffects$eval_with m p op rho e1 st = Out (Returned v1) st [] ==>
    buriObserverEffects$eval_with m p op rho e2 st = Out (Returned v2) st [] ==>
    buriObserverEffects$eval_with (SUC m) p op rho (Call f [e1;e2]) st =
    buriObserverEffects$eval_with m p op (buriNative$arguments (buriNative$params d) [v1;v2]) (buriNative$body d) st``),
 ("assert_boolean_body", ``!op. chez_assert_ops op ==> !n v st. n >= 3 ==>
    buriObserverEffects$eval_with n P op (rho1 v) (buriNative$body assert_boolean_def) st =
    (if is_bool v then Out (Returned v) st [] else op "error" (assert_message ++ [v]) st)``),
("guarded_if", ``!op. chez_assert_ops op ==>
    !m rho t a b st w. m >= 4 ==>
    buriObserverEffects$eval_with m buriSchemeWrappers$P op rho t st =
      buriObserverEffects$Out (buriNative$Returned w) st [] ==>
    (let res = buriObserverEffects$eval_with (SUC (SUC m)) buriSchemeWrappers$P op rho
                 (buriNative$If (buriNative$Call "kl:_scm.assert-boolean" [t]) a b) st in
     case w of
       buriNative$Boolean T => res = buriObserverEffects$eval_with (SUC m) buriSchemeWrappers$P op rho a st
     | buriNative$Boolean F => res = buriObserverEffects$eval_with (SUC m) buriSchemeWrappers$P op rho b st
     | _ => res = op "error" (assert_message ++ [w]) st /\
            (case buriObserverEffects$answer res of buriNative$Returned _ => F | _ => T))``),
 ("c2", ``!op m f a b st. buriSchemeWrappers$P f = NONE ==>
    buriObserverEffects$eval_with (SUC (SUC m)) buriSchemeWrappers$P op (rho2 a b)
      (buriNative$Call f [buriNative$Var "a"; buriNative$Var "b"]) st = op f [a;b] st``),
 ("c1a", ``!op m f a b st. buriSchemeWrappers$P f = NONE ==>
    buriObserverEffects$eval_with (SUC (SUC m)) buriSchemeWrappers$P op (rho2 a b)
      (buriNative$Call f [buriNative$Var "a"]) st = op f [a] st``),
 ("c1b", ``!op m f a b st. buriSchemeWrappers$P f = NONE ==>
    buriObserverEffects$eval_with (SUC (SUC m)) buriSchemeWrappers$P op (rho2 a b)
      (buriNative$Call f [buriNative$Var "b"]) st = op f [b] st``),
("recurse_car", ``!op. chez_equality_ops op ==>
   !m a1 a2 b1 b2 st.
   buriObserverEffects$eval_with (SUC (SUC (SUC m))) P op
     (rho2 (buriNative$Pair a1 a2) (buriNative$Pair b1 b2))
     (buriNative$Call "kl:=" [buriNative$Call "car" [buriNative$Var "a"];
                             buriNative$Call "car" [buriNative$Var "b"]]) st =
   buriObserverEffects$eval_with (SUC (SUC m)) P op (rho2 a1 b1) eq_body st``),
 ("recurse_cdr", ``!op. chez_equality_ops op ==>
   !m a1 a2 b1 b2 st.
   buriObserverEffects$eval_with (SUC (SUC (SUC m))) P op
     (rho2 (buriNative$Pair a1 a2) (buriNative$Pair b1 b2))
     (buriNative$Call "kl:=" [buriNative$Call "cdr" [buriNative$Var "a"];
                             buriNative$Call "cdr" [buriNative$Var "b"]]) st =
   buriObserverEffects$eval_with (SUC (SUC m)) P op (rho2 a2 b2) eq_body st``),
 ("kl_eq_data", ``!op. chez_equality_ops op ==>
   !a b st n. data a = T ==> data b = T ==> n >= bound a ==>
   buriObserverEffects$eval_with n P op (rho2 a b) eq_body st =
   buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean (buriNative$same a b))) st []``),
 ("of_string_inj", ``!s t. buriKLSyntax$of_string s = buriKLSyntax$of_string t ==> s = t``),
("text_of", ``!s t.
   buriKLSyntax$text_eqb (buriKLSyntax$of_string s) (buriKLSyntax$of_string t) = (s = t)``),
 ("rep_data", ``!a a'. rep_s a a' ==> data a' = T``),
 ("eq_depth_cons", ``!Pr h d a1 a2 b1 b2.
   buriKLValue$eq_depth Pr h (SUC d) (buriKLValue$VCons a1 a2) (buriKLValue$VCons b1 b2) =
   (case buriKLValue$eq_depth Pr h (SUC d) a1 b1 of
      SOME T => buriKLValue$eq_depth Pr h (SUC d) a2 b2
    | SOME F => SOME F
    | NONE => NONE)``),
 ("eq_depth_rep", ``!Pr h d a a'. rep_s a a' ==> !b b'. rep_s b b' ==>
   buriKLValue$eq_depth Pr h (SUC d) a b = SOME (buriNative$same a' b')``),
("stock_equality_refines_rule", ``!op. chez_equality_ops op ==>
    !Pr s a a' b b' st. rep_s a a' ==> rep_s b b' ==>
    ?r. buriKLPrimitives$rule_equal Pr [a;b] s =
          buriKLPrimitives$ret (buriKLValue$VBool r) s /\
        (!n. n >= bound a' ==>
          buriObserverEffects$eval_with n P op (rho2 a' b') eq_body st =
          Out (Returned (Boolean r)) st [])``),
 ("stock_matches_replacement", ``!op. chez_equality_ops op ==>
    !a b st n. data a = T ==> data b = T ==> n >= bound a ==>
    SOME (buriObserverEffects$answer (buriObserverEffects$eval_with n P op (rho2 a b) eq_body st)) =
    OPTION_MAP Returned (buriNative$primitive "equal?" [a;b])``),
 ("stock_mixed_exactness", ``!op t.
    (!st. op "eq?" [Integer 1;Inexact t] st = Out (Returned (Boolean F)) st []) ==>
    yields op "number?" [Integer 1] (Boolean T) ==>
    yields op "number?" [Inexact t] (Boolean T) ==>
    yields op "=" [Integer 1;Inexact t] (Boolean T) ==>
    !st. buriObserverEffects$eval_with 9 P op (rho2 (Integer 1) (Inexact t)) eq_body st =
           Out (Returned (Boolean T)) st [] /\
         buriNative$same (Integer 1) (Inexact t) = F``),
 ("model_ops_satisfiable", ``chez_equality_ops model_op /\ chez_assert_ops model_op``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL SchemeWrappers.SchemeWrappers." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SchemeWrappers.SchemeWrappers." goals;
val _ = export_theory();
