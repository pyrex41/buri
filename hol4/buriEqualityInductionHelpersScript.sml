open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriNativeHelpersTheory
     buriEqualityInductionOracleTheory buriEqualityInductionModelTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionEquationsInputTheory
     buriEqualityInductionTheoryInputTheory buriEqualityInductionKernelInputTheory
     buriNativeTheory buriEqualityInductionSpecsTheory;
val _ = new_theory "buriEqualityInductionHelpers";
val _ = numLib.prefer_num();

val goals = [
("ask_ctxh", ``!k C v.
   buriEqualityInductionSpecs$ask k "kl:buri.context-h?" [C] = SOME v ==> v = Boolean (r_ctxh C)``),
 ("ask_ctx", ``!k C v.
   buriEqualityInductionSpecs$ask k "kl:buri.context?" [C] = SOME v ==> v = Boolean (r_ctx C)``),
 ("ask_substvar", ``!k x b v.
   buriEqualityInductionSpecs$ask k "kl:buri.subst-var" [x;b] = SOME v ==> v = subst_var x b``),
 ("ask_substitute", ``!k.
   (!t sub v. buriEqualityInductionSpecs$ask k "kl:buri.subst" [t;sub] = SOME v ==> v = r_subst t sub) /\
   (!a sub v. buriEqualityInductionSpecs$ask k "kl:buri.substs" [a;sub] = SOME v ==> v = r_substs a sub)``),
("ask_subst", ``!k t sub v. ask k "kl:buri.subst" [t;sub] = SOME v ==> v = r_subst t sub``),
 ("ask_rule", ``!k n rs v. ask k "kl:buri.rule" [n;rs] = SOME v ==> v = r_rule n rs``),
 ("ask_fresh", ``!k xs ys v. ask k "kl:buri.fresh?" [xs;ys] = SOME v ==> v = Boolean (r_fresh xs ys)``),
 ("ask_ziph", ``!k x y z v. ask k "kl:buri.zip-h" [x;y;z] = SOME v ==>
   v = (case tagged "zipped" z of
          SOME zs => L [sym "zipped";Pair (L [x;y]) zs]
        | NONE => mismatch)``),
("ask_zip", ``!k xs ys v.
   ask k "kl:buri.zip" [xs;ys] = SOME v ==> v = r_zip xs ys``),
 ("ask_vars", ``!k ns v.
   ask k "kl:buri.variables" [ns] = SOME v ==> v = r_vars ns``),
 ("ask_ihyps", ``!k bs x g l r v.
   ask k "kl:buri.induction-hyps" [bs;x;g;l;r] = SOME v ==> v = r_ihyps bs x g l r``),
 ("ask_resolve", ``!k ref hs ls v.
   ask k "kl:buri.resolve" [ref;hs;ls] = SOME v ==> v = r_resolve ref hs ls``),
("ask_head", ``!k x ts v.
   buriEqualityInductionSpecs$ask k "kl:buri.replace-head" [x;ts] = SOME v ==>
   v = r_head x ts``),
 ("ask_tail", ``!k t x v.
   buriEqualityInductionSpecs$ask k "kl:buri.replace-tail" [t;x] = SOME v ==>
   v = r_tail t x``),
 ("ask_rapp", ``!k f x v.
   buriEqualityInductionSpecs$ask k "kl:buri.replace-app" [f;x] = SOME v ==>
   v = r_rapp f x``),
 ("head_pos", ``!w xs ts.
   r_head w xs = L [sym "replaced-args";ts] ==>
   (?t. w = L [sym "replaced";t] /\ ts = Pair t xs)``),
("tail_pos",
  ``!x w ts. r_tail x w = L [sym "replaced-args"; ts] ==>
      ?ts'. w = L [sym "replaced-args"; ts'] /\ ts = Pair x ts'``),
 ("rapp_pos",
  ``!f w t. r_rapp f w = L [sym "replaced"; t] ==>
      ?ts. w = L [sym "replaced-args"; ts] /\ t = Pair f ts``),
 ("run_ask",
  ``!n s vs v. buriNative$run n buriEqualityInductionSpecs$program s vs = Returned v ==>
      buriEqualityInductionSpecs$ask (SUC n) s vs = SOME v``),
 ("native_sort",
  ``!n t C v. buriNative$run n buriEqualityInductionSpecs$program "kl:buri.sort" [t; C] = Returned v ==>
      v = r_sort t C``),
("native_subst",
  ``!n t sub v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.subst" [t;sub] = Returned v ==>
    v = r_subst t sub``),
 ("native_context",
  ``!n C v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.context?" [C] = Returned v ==>
    v = Boolean (r_ctx C)``),
 ("native_rule",
  ``!n name rs v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.rule" [name;rs] = Returned v ==>
    v = r_rule name rs``),
 ("native_theory",
  ``!n v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.theory" [] = Returned v ==>
    v = theory_value``),
("native_ihyps", ``!n bs x g l r v.
   buriNative$run n buriEqualityInductionSpecs$program "kl:buri.induction-hyps"
     [bs;x;g;l;r] = Returned v ==>
   v = buriEqualityInductionModel$r_ihyps bs x g l r``),
 ("native_zip", ``!n xs ys v.
   buriNative$run n buriEqualityInductionSpecs$program "kl:buri.zip"
     [xs;ys] = Returned v ==>
   v = buriEqualityInductionModel$r_zip xs ys``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionHelpers.EqualityInductionHelpers." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionHelpers.EqualityInductionHelpers." goals;
val _ = export_theory();
