open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory buriNativeCompositionTheory buriNativeRuntimeTheory
     buriObserverEffectsTheory buriCompilerPassInputTheory;
val _ = new_theory "buriCompilerPassCorrect";
Definition P_def:
 P = buriNative$lookup compiler_pass_program
End
Definition let_one_def:
 let_one binding body = L [Symbol "let";L [binding];body]
End
Definition let_many_def:
 let_many bindings body = L [Symbol "let*";bindings;body]
End
val goals = [
 ("captured_merge_many", ``!binding bindings body.
 runs P "kl:_scm.merge-nested-lets" [let_one binding (let_many bindings body)]
 (let_many (Pair binding bindings) body)``),
 ("captured_merge_two", ``!a b body.
 runs P "kl:_scm.merge-nested-lets" [let_one a (let_one b body)]
 (let_many (L [a;b]) body)``),
 ("captured_merge_two_machine", ``!a b body. ?steps.
 buriNativeRuntime$invoke steps compiler_pass_program "kl:_scm.merge-nested-lets"
 [let_one a (let_one b body)] = Returned (let_many (L [a;b]) body)``),
 ("decode_one", ``!n x a b.
 decode (SUC n) (let_one (L [Symbol x;a]) b) =
 (case decode n b of NONE => NONE | SOME b =>
   (case decode n a of NONE => NONE | SOME a =>
   SOME (Let x a b)))``),
 ("decode_two", ``!n x y a b c.
 decode (SUC n) (let_many (L [L [Symbol x;a];L [Symbol y;b]]) c) =
 (case decode n c of NONE => NONE | SOME c =>
   (case decode n b of NONE => NONE | SOME b =>
   (case decode n a of NONE => NONE | SOME a =>
   SOME (Let x a (Let y b c)))))``),
 ("merge_two_decodes", ``!n x y av bv cv a b c.
 decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
 decode n bv = SOME b ==> decode n cv = SOME c ==>
 decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_one (L [Symbol y;bv]) cv)) =
 SOME (Let x a (Let y b c)) /\
 decode (SUC n) (let_many (L [L [Symbol x;av];L [Symbol y;bv]]) cv) =
 SOME (Let x a (Let y b c))``),
 ("merge_two_preserves", ``!n x y av bv cv a b c p rho fuel.
 decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
 decode n bv = SOME b ==> decode n cv = SOME c ==>
 (case decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_one (L [Symbol y;bv]) cv)) of
   SOME e => buriNative$eval fuel p rho e | NONE => Unsupported) =
 (case decode (SUC n) (let_many (L [L [Symbol x;av];L [Symbol y;bv]]) cv) of
   SOME e => buriNative$eval fuel p rho e | NONE => Unsupported)``),
 ("merge_two_preserves_effects", ``!n x y av bv cv a b c p compiler activate rho fuel previous.
 decode (SUC n) av = SOME a ==> decode n av = SOME a ==>
 decode n bv = SOME b ==> decode n cv = SOME c ==>
 (case decode (SUC (SUC n)) (let_one (L [Symbol x;av]) (let_one (L [Symbol y;bv]) cv)) of
   SOME e => buriObserverEffects$eval fuel p compiler activate rho e previous
 | NONE => Out Unsupported previous []) =
 (case decode (SUC n) (let_many (L [L [Symbol x;av];L [Symbol y;bv]]) cv) of
   SOME e => buriObserverEffects$eval fuel p compiler activate rho e previous
 | NONE => Out Unsupported previous [])``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL CompilerPassCorrect.CompilerPassCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CompilerPassCorrect.CompilerPassCorrect." goals;
val _ = export_theory();
