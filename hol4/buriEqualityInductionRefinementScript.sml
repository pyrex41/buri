open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeSimulationTheory buriEqualityInductionOracleTheory buriEqualityInductionModelTheory buriEqualityInductionSpecsTheory buriEqualityInductionHelpersTheory buriEqualityInductionKernelTheory buriEqualityInductionDriversTheory buriNativeTheory;
val _ = new_theory "buriEqualityInductionRefinement";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P"];
Definition drivers_ok_def:
 drivers_ok k <=> (
   (* d_bundle *)
   (!b ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.bundle-h" [b;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionKernel$r_bundle b ls n) /\
   (* d_next *)
   (!res name ctx l r rest ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.bundle-next" [res;name;ctx;l;r;rest;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionDrivers$next1 res name ctx l r rest ls n) /\
   (* d_goal *)
   (!ctx l r u.
      buriEqualityInductionSpecs$ask k "kl:buri.goal?" [ctx;l;r] = SOME u ==>
      u = buriNative$Boolean (buriEqualityInductionModel$r_goal ctx l r)) /\
   (* d_theorem *)
   (!ctx l r p ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.check-theorem" [ctx;l;r;p;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionKernel$r_theorem ctx l r p ls n) /\
   (* d_cases *)
   (!ctors cases X ctx l r ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.check-cases" [ctors;cases;X;ctx;l;r;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionKernel$r_cases ctors cases X ctx l r ls n) /\
   (* d_bound *)
   (!z ctor ctors cases ns steps X ctx l r ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.check-case-bound" [z;ctor;ctors;cases;ns;steps;X;ctx;l;r;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionDrivers$bound1 z ctor ctors cases ns steps X ctx l r ls n) /\
   (* d_steps *)
   (!l r steps ctx hs ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.check-steps" [l;r;steps;ctx;hs;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionKernel$r_steps l r steps ctx hs ls n) /\
   (* d_csr *)
   (!e path dir l r steps ctx hs ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.check-step-result" [e;path;dir;l;r;steps;ctx;hs;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionDrivers$csr1 e path dir l r steps ctx hs ls n) /\
   (* d_after *)
   (!x r steps ctx hs ls n u.
      buriEqualityInductionSpecs$ask k "kl:buri.after-rewrite" [x;r;steps;ctx;hs;ls;buriNative$Integer n] = SOME u ==>
      u = buriEqualityInductionDrivers$after1 x r steps ctx hs ls n) /\
   (* d_inst *)
   (!rl sub ctx u.
      buriEqualityInductionSpecs$ask k "kl:buri.instantiate" [rl;sub;ctx] = SOME u ==>
      u = buriEqualityInductionModel$r_inst rl sub ctx) /\
   (* d_substn *)
   (!vars sub ctx u.
      buriEqualityInductionSpecs$ask k "kl:buri.substitution?" [vars;sub;ctx] = SOME u ==>
      u = buriNative$Boolean (buriEqualityInductionModel$r_substitution vars sub ctx)) /\
   (* d_replace *)
   (!t p a b u.
      buriEqualityInductionSpecs$ask k "kl:buri.replace" [t;p;a;b] = SOME u ==>
      u = buriEqualityInductionModel$r_replace t p a b) /\
   (* d_rarg *)
   (!args z is a b u.
      buriEqualityInductionSpecs$ask k "kl:buri.replace-arg" [args;buriNative$Integer z;is;a;b] = SOME u ==>
      u = buriEqualityInductionModel$r_rarg args z is a b) /\
   (* d_str *)
   (!z u.
      buriEqualityInductionSpecs$ask k "kl:str" [buriNative$Integer z] = SOME u ==>
      u = buriNative$Text (buriNative$spelling z)) /\
   (* d_digits *)
   (!s u.
      buriEqualityInductionSpecs$ask k "kl:buri.digits?" [buriNative$Text s] = SOME u ==>
      u = buriNative$Boolean (buriEqualityInductionDrivers$alldig s)) /\
   (* d_unsigned *)
   (!s u.
      buriEqualityInductionSpecs$ask k "kl:buri.unsigned-spelling?" [buriNative$Text s] = SOME u ==>
      u = buriNative$Boolean (buriEqualityInductionDrivers$unsigned s)) /\
   (* d_ispell *)
   (!s u.
      buriEqualityInductionSpecs$ask k "kl:buri.integer-spelling?" [buriNative$Text s] = SOME u ==>
      u = buriNative$Boolean (buriEqualityInductionDrivers$ispell s)) /\
   (* d_exact *)
   (!z u.
      buriEqualityInductionSpecs$ask k "kl:buri.exact-integer?" [buriNative$Integer z] = SOME u ==>
      u = buriNative$Boolean (buriEqualityInductionDrivers$ispell (buriNative$spelling z))) /\
   (* d_nat *)
   (!i u.
      buriEqualityInductionSpecs$ask k "kl:buri.nat?" [i] = SOME u ==>
      u = buriNative$Boolean (case i of buriNative$Integer z => 0 <= z | _ => F)))
End

Definition guard_model_def:
 guard_model handler r =
   (case r of buriNative$Raised _ _ => buriNative$Returned handler | other => other)
End

Definition captured_check_bundle_def:
 captured_check_bundle n theory bundle budget =
   guard_model (buriEqualityInductionModel$rejected "malformed-evidence")
     (buriNative$eval n (buriNative$lookup buriEqualityInductionSpecs$program)
       (buriNative$arguments buriEqualityInductionDrivers$p_cb [theory;bundle;budget])
       buriEqualityInductionDrivers$g_cb)
End

val goals = [
("enter", ``!k s vs w ps b.
   buriNative$lookup buriEqualityInductionSpecs$program s = SOME (Def ps b) ==>
   agree buriEqualityInductionSpecs$defined kl b = T ==>
   buriEqualityInductionSpecs$ask (SUC k) s vs = SOME w ==>
   buriEqualityInductionOracle$step kl (buriEqualityInductionSpecs$ask k)
     (buriNative$arguments ps vs) b = SOME w``),
 ("ask_assert_id", ``!k w u.
   buriEqualityInductionSpecs$ask k "kl:_scm.assert-boolean" [w] = SOME u ==> u = w``),
 ("nat_exact", ``!i.
   (case i of Integer z => z >= (0:int) /\ ispell (buriNative$spelling z) | _ => F) =
   (case i of Integer z => (0:int) <= z | _ => F)``),
 ("drivers", ``!k. drivers_ok k``),
("native_bundle", ``!n b ls z v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.bundle-h" [b;ls;Integer z] = Returned v ==>
    v = buriEqualityInductionKernel$r_bundle b ls z``),
 ("native_steps", ``!n l r steps C hs ls z v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.check-steps" [l;r;steps;C;hs;ls;Integer z] = Returned v ==>
    v = buriEqualityInductionKernel$r_steps l r steps C hs ls z``),
 ("native_theorem", ``!n C l r p ls z v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.check-theorem" [C;l;r;p;ls;Integer z] = Returned v ==>
    v = buriEqualityInductionKernel$r_theorem C l r p ls z``),
 ("native_cases", ``!n ctors cases X C l r ls z v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.check-cases" [ctors;cases;X;C;l;r;ls;Integer z] = Returned v ==>
    v = buriEqualityInductionKernel$r_cases ctors cases X C l r ls z``),
 ("native_instantiate", ``!n rl sub C v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.instantiate" [rl;sub;C] = Returned v ==>
    v = buriEqualityInductionModel$r_inst rl sub C``),
 ("native_substitution", ``!n vars sub C v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.substitution?" [vars;sub;C] = Returned v ==>
    v = Boolean (buriEqualityInductionModel$r_substitution vars sub C)``),
 ("native_replace", ``!n t p a b v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.replace" [t;p;a;b] = Returned v ==>
    v = buriEqualityInductionModel$r_replace t p a b``),
 ("native_goal", ``!n C l r v.
    buriNative$run n buriEqualityInductionSpecs$program "kl:buri.goal?" [C;l;r] = Returned v ==>
    v = Boolean (buriEqualityInductionModel$r_goal C l r)``),
("native_nat", ``!n i v.
   buriNative$run n buriEqualityInductionSpecs$program "kl:buri.nat?" [i] = Returned v ==>
   v = Boolean (case i of Integer z => 0 <= z | _ => F)``),
 ("captured_bundle_sound", ``!n B z out.
   buriNative$run n buriEqualityInductionSpecs$program "kl:buri.bundle-h" [B;Nil;Integer z] =
   Returned (accepted out) ==> all_ok out``),
 ("check_bundle_captured", ``
   buriNative$lookup buriEqualityInductionSpecs$program "kl:buri.check-bundle" =
     SOME (Def p_cb (Call "guard" [h_cb;g_cb])) /\
   p_cb = ["V5960";"V5961";"V5962"] /\
   h_cb = Call "Z5963" [Call "else" [Call "list" [Lit (Symbol "rejected");Lit (Symbol "malformed-evidence")]]]``),
 ("native_guarded_body", ``!n theoryArg B N v.
   buriNative$eval n (buriNative$lookup buriEqualityInductionSpecs$program)
     (arguments p_cb [theoryArg;B;N]) g_cb = Returned v ==>
   v = r_check_bundle theoryArg B N``),
 ("captured_check_bundle_refines", ``!n theoryArg B N v.
   captured_check_bundle n theoryArg B N = Returned v ==>
   v = r_check_bundle theoryArg B N \/ v = rejected "malformed-evidence"``),
 ("captured_check_bundle_sound", ``!n theoryArg B N out.
   captured_check_bundle n theoryArg B N = Returned (accepted out) ==>
   same theoryArg theory_value = T /\ all_ok out``),
 ("captured_false_lemma_never_accepted", ``!n theoryArg B N out name.
   captured_check_bundle n theoryArg B N = Returned (accepted out) ==>
   ~entry_in (L [name;L [L [sym "x";sym "nat"]];buriEqualityInductionModel$v "x";
                 ap "succ" [buriEqualityInductionModel$v "x"]]) out``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionRefinement.EqualityInductionRefinement." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionRefinement.EqualityInductionRefinement." goals;
val _ = export_theory();
