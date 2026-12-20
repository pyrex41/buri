open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriOrderCallInputTheory buriNativeHelpersTheory buriNativeTheory buriObserverEffectsTheory;
val _ = new_theory "buriOrderCallCorrect";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["program","operation","invoke"];

Definition occurrences_def:
 (occurrences name (buriNative$Symbol s) = if name = s then 1 else 0) /\
 (occurrences name (buriNative$Pair a b) = occurrences name a + occurrences name b) /\
 (occurrences name _ = 0)
End

Definition program_def:
 program = buriOrderCallInput$order_call_program ++ buriNativeHelpers$helpers
End

Definition operation_def:
 operation fresh opr vs st =
   buriObserverEffects$Out
    (if opr = "kl:gensym" /\ vs = [buriNative$Symbol "arg"] then buriNative$Returned (buriNative$Symbol fresh)
     else if opr = "kl:occurrences" then
       (case vs of [buriNative$Symbol name;syntax] => buriNative$Returned (buriNative$Integer (&(occurrences name syntax)))
                 | _ => buriNative$external opr vs)
     else if opr = "kl:not" then
       (case vs of [buriNative$Boolean b] => buriNative$Returned (buriNative$Boolean (~b)) | _ => buriNative$external opr vs)
     else if opr = "kl:reverse" then
       (case vs of [syntax] =>
          (case buriNative$elements syntax of SOME xs => buriNative$Returned (buriNative$L (REVERSE xs)) | NONE => buriNative$Unsupported)
        | _ => buriNative$external opr vs)
     else if opr = "begin" then buriNative$Returned (if vs = [] then buriNative$Nil else LAST vs)
     else buriNative$external opr vs) st []
End

Definition invoke_def:
 invoke fuel fresh name args =
   case buriNative$lookup program name of
     SOME d => buriObserverEffects$eval_with fuel (buriNative$lookup program) (operation fresh)
                 (buriNative$arguments (buriNative$params d) args) (buriNative$body d) buriNative$Nil
   | NONE => buriObserverEffects$Out buriNative$Unsupported buriNative$Nil []
End

Definition fresh_rho_def:
 fresh_rho used = buriNative$arguments ["V5973"] [used]
End

Definition call_input_def:
 call_input = buriNative$L [buriNative$Symbol "combine";buriNative$L [buriNative$Symbol "left"];buriNative$L [buriNative$Symbol "right"]]
End

Definition call_output_def:
 call_output = buriNative$L [buriNative$Symbol "let";buriNative$L [buriNative$L [buriNative$Symbol "arg-proof";buriNative$L [buriNative$Symbol "left"]]];
                  buriNative$L [buriNative$Symbol "combine";buriNative$Symbol "arg-proof";buriNative$L [buriNative$Symbol "right"]]]
End

val goals = [
("gensym_step",
  ``!n fresh used.
    eval_with (SUC (SUC n)) (buriNative$lookup program) (operation fresh) (fresh_rho used)
      (Call "kl:gensym" [Lit (Symbol "arg")]) Nil = Out (Returned (Symbol fresh)) Nil []``),
 ("occurrence_guard",
  ``!n fresh used.
    eval_with (SUC (SUC (SUC n))) (buriNative$lookup program) (operation fresh)
      (buriNative$bind (fresh_rho used) "W5974" (Symbol fresh))
      (Call "eqv?" [Lit (Integer 0); Call "kl:occurrences" [Var "W5974"; Var "V5973"]]) Nil =
    Out (Returned (Boolean ((0:int) = &(occurrences fresh used)))) Nil []``),
 ("captured_fresh_accepts_absent",
  ``!n fresh used. occurrences fresh used = 0 ==>
    invoke (SUC (SUC (SUC (SUC (SUC n))))) fresh "kl:_scm.fresh-call-variable" [used] =
    Out (Returned (Symbol fresh)) Nil []``),
 ("collision_step",
  ``!n fresh used. occurrences fresh used <> 0 ==>
    invoke (SUC (SUC (SUC (SUC (SUC n))))) fresh "kl:_scm.fresh-call-variable" [used] =
    invoke (SUC (SUC n)) fresh "kl:_scm.fresh-call-variable" [used]``),
 ("captured_collision_exhausts",
  ``!fuel fresh used. occurrences fresh used <> 0 ==>
    invoke fuel fresh "kl:_scm.fresh-call-variable" [used] = Out Exhausted Nil []``),
 ("occurrences_pair_absent",
  ``!fresh a b. occurrences fresh (Pair a b) = 0 ==>
    occurrences fresh a = 0 /\ occurrences fresh b = 0``),
 ("fresh_is_distinct",
  ``!fresh name. occurrences fresh (Symbol name) = 0 ==> fresh <> name``),
 ("two_computations_preserve_effects",
  ``!operation rho state tmp f g h.
    eval_with 3 (λx. NONE) operation rho (Call f [Call g []; Call h []]) state =
    eval_with 4 (λx. NONE) operation rho
      (Let tmp (Call g []) (Call f [Var tmp; Call h []])) state``),
("captured_quote_is_simple", ``!fresh v.
   invoke 10 fresh "kl:_scm.simple-scheme-expression?" [L [Symbol "quote";v]] =
   Out (Returned (Boolean T)) Nil []``),
 ("captured_symbol_is_simple", ``!fresh name.
   invoke 10 fresh "kl:_scm.simple-scheme-expression?" [Symbol name] =
   Out (Returned (Boolean T)) Nil []``),
 ("captured_two_computations", ``
   invoke 80 "arg-proof" "kl:_scm.order-call" [call_input] =
   Out (Returned call_output) Nil []``),
 ("captured_two_computations_decode", ``
   buriNative$decode 10 call_input = SOME (Call "combine" [Call "left" [];Call "right" []]) /\
   buriNative$decode 10 call_output = SOME (Let "arg-proof" (Call "left" [])
     (Call "combine" [Var "arg-proof";Call "right" []]))``),
 ("captured_two_computations_preserve", ``!operation rho state.
   (case buriNative$decode 10 call_input of
      SOME e => buriObserverEffects$eval_with 3 (\_. NONE) operation rho e state
    | NONE => Out Unsupported state []) =
   (case buriNative$decode 10 call_output of
      SOME e => buriObserverEffects$eval_with 4 (\_. NONE) operation rho e state
    | NONE => Out Unsupported state [])``),
 ("captured_fresh_success_is_absent", ``!fuel fresh used v.
   invoke fuel fresh "kl:_scm.fresh-call-variable" [used] = Out (Returned v) Nil [] ==>
   v = Symbol fresh /\ occurrences fresh used = 0``),
 ("accepted_name_preserves_existing_bindings", ``!fuel fresh used v (rho:env) bound name.
   invoke fuel fresh "kl:_scm.fresh-call-variable" [used] = Out (Returned v) Nil [] ==>
   0 < occurrences name used ==> buriNative$bind rho fresh bound name = rho name``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL OrderCallCorrect.OrderCallCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "OrderCallCorrect.OrderCallCorrect." goals;
val _ = export_theory();
