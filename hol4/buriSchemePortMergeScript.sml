open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeCompositionTheory buriNativeSimulationTheory buriNativeRuntimeTheory buriObserverEffectsTheory buriCompilerPassInputTheory buriCompilerPassCorrectTheory buriNativeTheory;
val _ = new_theory "buriSchemePortMerge";
val _ = numLib.prefer_num();

val goals = [
("decode_prepend", ``!n x av bindings term.
   decode (SUC n) (let_many (Pair (L [Symbol x;av]) bindings) term) =
   (case decode (SUC n) (let_many bindings term) of
      SOME b => (case decode n av of SOME a => SOME (Let x a b) | NONE => NONE)
    | NONE => NONE)``),
 ("arbitrary_tail_decodes", ``!n x av bindings term a b.
   decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
   decode (SUC n) (let_many bindings term) = SOME b ==>
   decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_many bindings term)) = SOME (Let x a b) /\
   decode (SUC n) (let_many (Pair (L [Symbol x;av]) bindings) term) = SOME (Let x a b)``),
 ("arbitrary_tail_preserves", ``!n x av bindings term a b p rho fuel.
   decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
   decode (SUC n) (let_many bindings term) = SOME b ==>
   (case decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_many bindings term)) of
      SOME e => buriNative$eval fuel p rho e | NONE => Unsupported) =
   (case decode (SUC n) (let_many (Pair (L [Symbol x;av]) bindings) term) of
      SOME e => buriNative$eval fuel p rho e | NONE => Unsupported)``),
 ("arbitrary_tail_preserves_effects", ``!n x av bindings term a b p compiler activate rho fuel previous.
   decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
   decode (SUC n) (let_many bindings term) = SOME b ==>
   (case decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_many bindings term)) of
      SOME e => buriObserverEffects$eval fuel p compiler activate rho e previous
    | NONE => buriObserverEffects$Out Unsupported previous []) =
   (case decode (SUC n) (let_many (Pair (L [Symbol x;av]) bindings) term) of
      SOME e => buriObserverEffects$eval fuel p compiler activate rho e previous
    | NONE => buriObserverEffects$Out Unsupported previous [])``),
 ("captured_arbitrary_tail_preservation", ``!n x av bindings term a b.
   decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
   decode (SUC n) (let_many bindings term) = SOME b ==>
   ?target steps.
     buriNativeRuntime$invoke steps compiler_pass_program "kl:_scm.merge-nested-lets"
       [let_one (L [Symbol x;av]) (let_many bindings term)] = Returned target /\
     decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_many bindings term)) = SOME (Let x a b) /\
     decode (SUC n) target = SOME (Let x a b)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SchemePortMerge.SchemePortMerge." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SchemePortMerge.SchemePortMerge." goals;
val _ = export_theory();
