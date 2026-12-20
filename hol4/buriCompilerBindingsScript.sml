open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory buriNativeCompositionTheory buriNativeRuntimeTheory
     buriObserverEffectsTheory buriCompilerPassInputTheory buriCompilerPassCorrectTheory buriNativeSimulationTheory;
val _ = new_theory "buriCompilerBindings";
val _ = numLib.prefer_num();

Definition stable_def:
 stable bound syntax expression <=>
   !fuel. bound <= fuel ==> buriNative$decode fuel syntax = SOME expression
End

Definition binding_represents_def:
 binding_represents bound binding named <=>
   ?syntax. binding = buriNative$L [Symbol (FST named);syntax] /\
            stable bound syntax (SND named)
End

Definition nest_def:
 nest bindings body =
   FOLDR (\binding b. Let (FST binding) (SND binding) b) body bindings
End

Definition chain_def:
 (chain reader [] body = SOME body) /\
 (chain reader (binding::rest) body =
   case (buriNative$elements binding,chain reader rest body) of
     (SOME [Symbol name;syntax],SOME b) =>
       (case reader syntax of SOME a => SOME (Let name a b) | NONE => NONE)
   | _ => NONE)
End

val goals = [
("decode_sequence", ``!fuel bindings body.
   buriNative$decode (SUC fuel) (buriCompilerPassCorrect$let_many (L bindings) body) =
   (case buriNative$decode fuel body of
      SOME b => chain (buriNative$decode fuel) bindings b
    | NONE => NONE)``),
 ("chain_correct", ``!bound bindings parsed.
   LIST_REL (binding_represents bound) bindings parsed ==>
   !fuel body. bound <= fuel ==>
   chain (buriNative$decode fuel) bindings body = SOME (nest parsed body)``),
 ("literal_stable", ``!v. stable 1 (L [Symbol "quote";v]) (Lit v)``),
 ("variable_stable", ``!name. stable 1 (Symbol name) (Var name)``),
("if_stable", ``!bound c a b ce ae be.
   stable bound c ce ==> stable bound a ae ==> stable bound b be ==>
   stable (SUC bound) (L [Symbol "if";c;a;b]) (If ce ae be)``),
 ("let_stable", ``!bound name a b ae be.
   stable bound a ae ==> stable bound b be ==>
   stable (SUC bound) (let_one (L [Symbol name;a]) b) (Let name ae be)``),
 ("merge_many_decodes", ``!bound fuel name syntax ae bindings parsed body be.
   stable bound syntax ae ==> LIST_REL (binding_represents bound) bindings parsed ==>
   stable bound body be ==> bound <= fuel ==>
   decode (SUC (SUC fuel)) (let_one (L [Symbol name;syntax]) (let_many (L bindings) body)) =
     SOME (Let name ae (nest parsed be)) /\
   decode (SUC fuel) (let_many (L (L [Symbol name;syntax]::bindings)) body) =
     SOME (Let name ae (nest parsed be))``),
 ("merge_many_preserves", ``!bound fuel name syntax ae bindings parsed body be p rho budget.
   stable bound syntax ae ==> LIST_REL (binding_represents bound) bindings parsed ==>
   stable bound body be ==> bound <= fuel ==>
   (case decode (SUC (SUC fuel)) (let_one (L [Symbol name;syntax]) (let_many (L bindings) body)) of
      SOME e => buriNative$eval budget p rho e | NONE => Unsupported) =
   (case decode (SUC fuel) (let_many (L (L [Symbol name;syntax]::bindings)) body) of
      SOME e => buriNative$eval budget p rho e | NONE => Unsupported)``),
("merge_many_preserves_effects", ``
  !bound fuel name syntax ae bindings parsed body be p operation rho budget previous.
    stable bound syntax ae ==>
    LIST_REL (binding_represents bound) bindings parsed ==>
    stable bound body be ==> bound <= fuel ==>
    (case buriNative$decode (SUC (SUC fuel))
       (let_one (L [Symbol name;syntax]) (let_many (L bindings) body)) of
       SOME e => buriObserverEffects$eval_with budget p operation rho e previous
     | NONE => Out Unsupported previous []) =
    (case buriNative$decode (SUC fuel)
       (let_many (L (L [Symbol name;syntax]::bindings)) body) of
       SOME e => buriObserverEffects$eval_with budget p operation rho e previous
     | NONE => Out Unsupported previous [])``),
 ("captured_many_machine_preserves", ``
  !bound fuel name syntax ae bindings parsed body be.
    stable bound syntax ae ==>
    LIST_REL (binding_represents bound) bindings parsed ==>
    stable bound body be ==> bound <= fuel ==>
    ?steps.
      buriNativeRuntime$invoke steps compiler_pass_program "kl:_scm.merge-nested-lets"
        [let_one (L [Symbol name;syntax]) (let_many (L bindings) body)] =
      Returned (let_many (L (L [Symbol name;syntax]::bindings)) body) /\
      (!p rho budget.
        (case buriNative$decode (SUC (SUC fuel))
           (let_one (L [Symbol name;syntax]) (let_many (L bindings) body)) of
           SOME e => buriNative$eval budget p rho e | NONE => Unsupported) =
        (case buriNative$decode (SUC fuel)
           (let_many (L (L [Symbol name;syntax]::bindings)) body) of
           SOME e => buriNative$eval budget p rho e | NONE => Unsupported))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL CompilerBindings.CompilerBindings." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CompilerBindings.CompilerBindings." goals;
val _ = export_theory();
