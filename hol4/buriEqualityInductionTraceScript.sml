open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeSimulationTheory buriNativeCompositionTheory buriEqualityInductionOracleTheory buriEqualityInductionModelTheory buriEqualityInductionSpecsTheory buriEqualityInductionHelpersTheory buriEqualityInductionKernelTheory buriEqualityInductionDriversTheory buriNativeTheory;
val _ = new_theory "buriEqualityInductionTrace";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["call", "dn", "body", "symeq", "symv", "single", "tm", "wfr", "idata", "numok", "oref", "tagged_flag", "source","v"];
val _ = type_abbrev ("call", ``:(string # buriNative$value list) # buriNative$value``);

Definition okcall_def:
 okcall ((s,vs),w) =
   (?n. buriNative$run n buriEqualityInductionSpecs$program s vs = buriNative$Returned w)
End

Definition dn_def:
 dn s = (buriEqualityInductionDrivers$kl s /\ s <> "kl:shen.f-error")
End

Definition stepT_def:
 (stepT oracle_fn (rho:string -> buriNative$value option) (buriNative$Lit v) = SOME (v,[])) /\
 (stepT oracle_fn rho (buriNative$Var s) =
    case rho s of SOME v => SOME (v,[]) | NONE => NONE) /\
 (stepT oracle_fn rho (buriNative$If c a b) =
    case stepT oracle_fn rho c of
      SOME (buriNative$Boolean F,k) =>
        (case stepT oracle_fn rho b of SOME (v,k') => SOME (v,k ++ k') | NONE => NONE)
    | SOME (_,k) =>
        (case stepT oracle_fn rho a of SOME (v,k') => SOME (v,k ++ k') | NONE => NONE)
    | NONE => NONE) /\
 (stepT oracle_fn rho (buriNative$Let s a b) =
    case stepT oracle_fn rho a of
      SOME (x,k) =>
        (case stepT oracle_fn (buriNative$bind rho s x) b of
           SOME (v,k') => SOME (v,k ++ k') | NONE => NONE)
    | NONE => NONE) /\
 (stepT oracle_fn rho (buriNative$And a b) =
    case stepT oracle_fn rho a of
      SOME (buriNative$Boolean F,k) => SOME (buriNative$Boolean F,k)
    | SOME (_,k) =>
        (case stepT oracle_fn rho b of SOME (v,k') => SOME (v,k ++ k') | NONE => NONE)
    | NONE => NONE) /\
 (stepT oracle_fn rho (buriNative$Or a b) =
    case stepT oracle_fn rho a of
      SOME (buriNative$Boolean F,k) =>
        (case stepT oracle_fn rho b of SOME (v,k') => SOME (v,k ++ k') | NONE => NONE)
    | SOME (v,k) => SOME (v,k)
    | NONE => NONE) /\
 (stepT oracle_fn rho (buriNative$Call s es) =
    case manyT oracle_fn rho es of
      SOME (vs,k) =>
        (if dn s then
           (case oracle_fn s vs of SOME w => SOME (w,k ++ [((s,vs),w)]) | NONE => NONE)
         else (case buriNative$external s vs of buriNative$Returned w => SOME (w,k) | _ => NONE))
    | NONE => NONE) /\
 (manyT oracle_fn rho [] = SOME ([],[])) /\
 (manyT oracle_fn rho (e::es) =
    case stepT oracle_fn rho e of
      SOME (v,k) =>
        (case manyT oracle_fn rho es of SOME (vs,k') => SOME (v::vs,k ++ k') | NONE => NONE)
    | NONE => NONE)
End

Definition Term_def:
 Term oracle_fn rho e =
   (case stepT oracle_fn rho e of SOME (_,cs) => EVERY okcall cs | NONE => F)
End

Definition oref_def:
 oref s vs =
   if s = "kl:=" then
     (case vs of [a;b] => SOME (buriNative$Boolean (buriNative$same a b)) | _ => NONE)
   else if s = "kl:_scm.assert-boolean" then
     (case vs of [w] => SOME w | _ => NONE)
   else if s = "kl:not" then
     (case vs of [w] => SOME (buriNative$Boolean (case w of buriNative$Boolean F => T | _ => F)) | _ => NONE)
   else if s = "kl:symbol?" then
     (case vs of [w] => SOME (buriNative$Boolean (buriEqualityInductionModel$is_sym w)) | _ => NONE)
   else if s = "kl:buri.nat?" then
     (case vs of [i] => SOME (buriNative$Boolean (case i of buriNative$Integer z => 0 <= z | _ => F)) | _ => NONE)
   else if s = "kl:buri.theory" then
     (case vs of [] => SOME buriEqualityInductionModel$theory_value | _ => NONE)
   else if s = "kl:buri.signature" then
     (case vs of [] => SOME buriEqualityInductionModel$signature_value | _ => NONE)
   else if s = "kl:buri.constructors" then
     (case vs of [] => SOME buriEqualityInductionModel$constructors_value | _ => NONE)
   else if s = "kl:buri.rules" then
     (case vs of [] => SOME buriEqualityInductionModel$rules_value | _ => NONE)
   else if s = "kl:buri.member?" then
     (case vs of [x;ys] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_mem x ys)) | _ => NONE)
   else if s = "kl:buri.unique?" then
     (case vs of [xs] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_uniq xs)) | _ => NONE)
   else if s = "kl:buri.append" then
     (case vs of [xs;ys] => SOME (buriEqualityInductionModel$r_app xs ys) | _ => NONE)
   else if s = "kl:buri.rev" then
     (case vs of [xs] => SOME (buriEqualityInductionModel$r_revh xs buriNative$Nil) | _ => NONE)
   else if s = "kl:buri.rev-h" then
     (case vs of [xs;a] => SOME (buriEqualityInductionModel$r_revh xs a) | _ => NONE)
   else if s = "kl:buri.get" then
     (case vs of [k;xs] => SOME (buriEqualityInductionModel$r_get k xs) | _ => NONE)
   else if s = "kl:buri.keys" then
     (case vs of [xs] => SOME (buriEqualityInductionModel$r_keys xs) | _ => NONE)
   else if s = "kl:buri.remove" then
     (case vs of [k;xs] => SOME (buriEqualityInductionModel$r_remove k xs) | _ => NONE)
   else if s = "kl:buri.all-symbols?" then
     (case vs of [xs] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_allsym xs)) | _ => NONE)
   else if s = "kl:buri.sig" then
     (case vs of [f;ss] => SOME (buriEqualityInductionModel$r_sig f ss) | _ => NONE)
   else if s = "kl:buri.sort" then
     (case vs of [t;ctx] => SOME (buriEqualityInductionModel$r_sort t ctx) | _ => NONE)
   else if s = "kl:buri.sort-app" then
     (case vs of [g;xs;ctx] => SOME (case buriEqualityInductionModel$sig_parts g of
       SOME (sorts,r) => if buriEqualityInductionModel$r_args xs sorts ctx then buriEqualityInductionModel$found r else buriEqualityInductionModel$missing | NONE => buriEqualityInductionModel$missing) | _ => NONE)
   else if s = "kl:buri.args?" then
     (case vs of [xs;ss;ctx] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_args xs ss ctx)) | _ => NONE)
   else if s = "kl:buri.context?" then
     (case vs of [ctx] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_ctx ctx)) | _ => NONE)
   else if s = "kl:buri.context-h?" then
     (case vs of [ctx] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_ctxh ctx)) | _ => NONE)
   else if s = "kl:buri.subst" then
     (case vs of [t;sigma] => SOME (buriEqualityInductionModel$r_subst t sigma) | _ => NONE)
   else if s = "kl:buri.substs" then
     (case vs of [a;sigma] => SOME (buriEqualityInductionModel$r_substs a sigma) | _ => NONE)
   else if s = "kl:buri.subst-var" then
     (case vs of [x;b] => SOME (buriEqualityInductionModel$subst_var x b) | _ => NONE)
   else if s = "kl:buri.rule" then
     (case vs of [n;rs] => SOME (buriEqualityInductionModel$r_rule n rs) | _ => NONE)
   else if s = "kl:buri.fresh?" then
     (case vs of [xs;ys] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_fresh xs ys)) | _ => NONE)
   else if s = "kl:buri.zip" then
     (case vs of [xs;ys] => SOME (buriEqualityInductionModel$r_zip xs ys) | _ => NONE)
   else if s = "kl:buri.zip-h" then
     (case vs of [x;y;z] => SOME (case buriEqualityInductionModel$tagged "zipped" z of
       SOME zs => buriNative$L [buriEqualityInductionModel$sym "zipped";buriNative$Pair (buriNative$L [x;y]) zs] | NONE => buriEqualityInductionModel$mismatch) | _ => NONE)
   else if s = "kl:buri.variables" then
     (case vs of [ns] => SOME (buriEqualityInductionModel$r_vars ns) | _ => NONE)
   else if s = "kl:buri.induction-hyps" then
     (case vs of [bs;x;g;l;r] => SOME (buriEqualityInductionModel$r_ihyps bs x g l r) | _ => NONE)
   else if s = "kl:buri.resolve" then
     (case vs of [reference;hs;ls] => SOME (buriEqualityInductionModel$r_resolve reference hs ls) | _ => NONE)
   else if s = "kl:buri.replace-head" then
     (case vs of [x;ts] => SOME (buriEqualityInductionModel$r_head x ts) | _ => NONE)
   else if s = "kl:buri.replace-tail" then
     (case vs of [t;x] => SOME (buriEqualityInductionModel$r_tail t x) | _ => NONE)
   else if s = "kl:buri.replace-app" then
     (case vs of [f;x] => SOME (buriEqualityInductionModel$r_rapp f x) | _ => NONE)
   else if s = "kl:buri.instantiate" then
     (case vs of [rl;sigma;ctx] => SOME (buriEqualityInductionModel$r_inst rl sigma ctx) | _ => NONE)
   else if s = "kl:buri.substitution?" then
     (case vs of [variables0;sigma;ctx] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_substitution variables0 sigma ctx)) | _ => NONE)
   else if s = "kl:buri.replace" then
     (case vs of [t;p;a;b] => SOME (buriEqualityInductionModel$r_replace t p a b) | _ => NONE)
   else if s = "kl:buri.replace-arg" then
     (case vs of [args;buriNative$Integer z;is;a;b] => SOME (buriEqualityInductionModel$r_rarg args z is a b) | _ => NONE)
   else if s = "kl:buri.goal?" then
     (case vs of [ctx;l;r] => SOME (buriNative$Boolean (buriEqualityInductionModel$r_goal ctx l r)) | _ => NONE)
   else if s = "kl:buri.check-steps" then
     (case vs of [l;r;steps;ctx;hs;ls;buriNative$Integer n] => SOME (buriEqualityInductionKernel$r_steps l r steps ctx hs ls n) | _ => NONE)
   else if s = "kl:buri.check-step-result" then
     (case vs of [e;path;dir;l;r;steps;ctx;hs;ls;buriNative$Integer n] => SOME (buriEqualityInductionDrivers$csr1 e path dir l r steps ctx hs ls n) | _ => NONE)
   else if s = "kl:buri.after-rewrite" then
     (case vs of [x;r;steps;ctx;hs;ls;buriNative$Integer n] => SOME (buriEqualityInductionDrivers$after1 x r steps ctx hs ls n) | _ => NONE)
   else if s = "kl:buri.check-cases" then
     (case vs of [ctors;cases;X;ctx;l;r;ls;buriNative$Integer n] => SOME (buriEqualityInductionKernel$r_cases ctors cases X ctx l r ls n) | _ => NONE)
   else if s = "kl:buri.check-case-bound" then
     (case vs of [z;ctor;ctors;cases;ns0;steps;X;ctx;l;r;ls;buriNative$Integer n] => SOME (buriEqualityInductionDrivers$bound1 z ctor ctors cases ns0 steps X ctx l r ls n) | _ => NONE)
   else if s = "kl:buri.check-theorem" then
     (case vs of [ctx;l;r;p;ls;buriNative$Integer n] => SOME (buriEqualityInductionKernel$r_theorem ctx l r p ls n) | _ => NONE)
   else if s = "kl:buri.bundle-h" then
     (case vs of [b;ls;buriNative$Integer n] => SOME (buriEqualityInductionKernel$r_bundle b ls n) | _ => NONE)
   else if s = "kl:buri.bundle-next" then
     (case vs of [res;name;ctx;l;r;rest;ls;buriNative$Integer n] => SOME (buriEqualityInductionDrivers$next1 res name ctx l r rest ls n) | _ => NONE)
   else if s = "kl:str" then
     (case vs of [buriNative$Integer z] => SOME (buriNative$Text (buriNative$spelling z)) | _ => NONE)
   else if s = "kl:buri.digits?" then
     (case vs of [buriNative$Text t] => SOME (buriNative$Boolean (buriEqualityInductionDrivers$alldig t)) | _ => NONE)
   else if s = "kl:buri.unsigned-spelling?" then
     (case vs of [buriNative$Text t] => SOME (buriNative$Boolean (buriEqualityInductionDrivers$unsigned t)) | _ => NONE)
   else if s = "kl:buri.integer-spelling?" then
     (case vs of [buriNative$Text t] => SOME (buriNative$Boolean (buriEqualityInductionDrivers$ispell t)) | _ => NONE)
   else if s = "kl:buri.exact-integer?" then
     (case vs of [buriNative$Integer z] => SOME (buriNative$Boolean (buriEqualityInductionDrivers$ispell (buriNative$spelling z))) | _ => NONE)
   else NONE
End

Definition idata_def:
 (idata (buriNative$Fraction x y) = F) /\
 (idata (buriNative$Inexact x) = F) /\
 (idata (buriNative$Pair a b) = (idata a /\ idata b)) /\
 (idata _ = T)
End
Definition numok_def:
 numok v = (case v of buriNative$Fraction _ _ => F | buriNative$Inexact _ => F | _ => T)
End
Definition lst_def:
 (lst buriNative$Nil = T) /\
 (lst (buriNative$Pair x r) = lst r) /\
 (lst _ = F)
End
Definition kv_def:
 (kv buriNative$Nil = T) /\
 (kv (buriNative$Pair (buriNative$Pair x (buriNative$Pair y buriNative$Nil)) r) = kv r) /\
 (kv _ = F)
End
Definition symeq_def:
 symeq s x = (case x of buriNative$Symbol t => s = t | _ => F)
End
Definition symv_def:
 symv f = symeq "v" f
End
Definition single_def:
 single a = (case a of buriNative$Pair _ buriNative$Nil => T | _ => F)
End
Definition tm_def:
 (tm (buriNative$Pair f args) = ((symv f /\ single args) \/ tms args)) /\
 (tm _ = F) /\
 (tms buriNative$Nil = T) /\
 (tms (buriNative$Pair u r) = (tm u /\ tms r)) /\
 (tms _ = F)
End
Definition wfr_def:
 (wfr buriNative$Nil = T) /\
 (wfr (buriNative$Pair (buriNative$Pair x (buriNative$Pair y (buriNative$Pair l (buriNative$Pair r buriNative$Nil)))) rest) = (tm l /\ tm r /\ wfr rest)) /\
 (wfr _ = F)
End
Definition rl_ok_def:
 rl_ok rl = (case rl of buriNative$Pair (buriNative$Symbol _) (buriNative$Pair _ (buriNative$Pair l (buriNative$Pair r buriNative$Nil))) => tm l /\ tm r | _ => T)
End
Definition zok_def:
 zok z = (case buriEqualityInductionModel$tagged "zipped" z of SOME bs => kv bs | NONE => T)
End
Definition sigok_def:
 (sigok buriNative$Nil = T) /\
 (sigok (buriNative$Pair (buriNative$Pair x (buriNative$Pair y (buriNative$Pair z buriNative$Nil))) rest) = sigok rest) /\
 (sigok _ = F)
End
Definition tmv_def:
 (tmv (buriNative$Pair (buriNative$Pair x (buriNative$Pair v buriNative$Nil)) r) = (tm v /\ tmv r)) /\
 (tmv _ = T)
End

val goals = [
("mono", ``!n m rho e v. n <= m ==>
   buriNative$eval n (buriNative$lookup buriEqualityInductionSpecs$program) rho e = buriNative$Returned v ==>
   buriNative$eval m (buriNative$lookup buriEqualityInductionSpecs$program) rho e = buriNative$Returned v``),
 ("stepT_if", ``! $o rho c a b. stepT $o rho (buriNative$If c a b) =
   (case stepT $o rho c of
      SOME (x,k) => (case stepT $o rho (case x of buriNative$Boolean F => b | _ => a) of
                       SOME (v,k') => SOME (v,k ++ k') | NONE => NONE)
    | NONE => NONE)``),
 ("traced", ``! $o e rho v cs.
   buriEqualityInductionDrivers$agree buriEqualityInductionSpecs$defined dn e = T ==>
   stepT $o rho e = SOME (v,cs) ==> EVERY okcall cs ==>
   ?n. buriNative$eval n (buriNative$lookup buriEqualityInductionSpecs$program) rho e = buriNative$Returned v``),
 ("total_def", ``! $o s ps b vs.
   buriNative$lookup buriEqualityInductionSpecs$program s = SOME (buriNative$Def ps b) ==>
   buriEqualityInductionDrivers$agree buriEqualityInductionSpecs$defined dn b = T ==>
   (LENGTH ps = LENGTH vs) = T ==> Term $o (buriNative$arguments ps vs) b ==>
   ?n w. buriNative$run n buriEqualityInductionSpecs$program s vs = buriNative$Returned w``),
 ("tm_pair", ``!a b. tm (buriNative$Pair a b) =
   (case var_of (buriNative$Pair a b) of SOME _ => T | NONE => tms b)``),
 ("lst_keys", ``!C. lst (r_keys C) = T``),
 ("allsym_lst", ``!xs. r_allsym xs = T ==> lst xs = T``),
 ("kv_lst", ``!xs. kv xs = T ==> lst xs = T``),
 ("wfr_lst", ``!xs. wfr xs = T ==> lst xs = T``),
 ("ctxh_kv", ``!C. r_ctxh C = T ==> kv C = T``),
 ("ctx_kv", ``!C. r_ctx C = T ==> kv C = T``),
 ("kv_app", ``!a b. kv a = T ==> kv b = T ==> kv (r_app a b) = T``),
("kv_remove", ``!k xs. kv xs = T ==>
    kv (buriEqualityInductionModel$r_remove k xs) = T``),
 ("zok_zip", ``!xs ys. zok (buriEqualityInductionModel$r_zip xs ys) = T``),
 ("tmv_get", ``!x sub. tmv sub = T ==>
    tm (buriEqualityInductionModel$subst_var x (buriEqualityInductionModel$r_get x sub)) = T``),
 ("tm_subst", ``!t sub. tmv sub = T ==>
    (tm t = T ==>
    tm (buriEqualityInductionModel$r_subst t sub) = T) /\ (tms t = T ==>
    tms (buriEqualityInductionModel$r_substs t sub) = T)``),
 ("wfr_ihyps", ``!bs x g l r. tm l = T ==>
    tm r = T ==>
    wfr (buriEqualityInductionModel$r_ihyps bs x g l r) = T``),
 ("rl_rule", ``!n rs. wfr rs = T ==>
    rl_ok (buriEqualityInductionModel$r_rule n rs) = T``),
 ("wfr_rules", ``wfr buriEqualityInductionModel$rules_value = T``),
 ("sigok_signature", ``sigok buriEqualityInductionModel$signature_value = T``),
 ("rl_resolve", ``!ref hs ls. wfr hs = T ==>
    wfr ls = T ==>
    rl_ok (buriEqualityInductionModel$r_resolve ref hs ls) = T``),
 ("substitution_kv", ``!vars sub C. buriEqualityInductionModel$r_substitution vars sub C = T ==>
    kv sub = T``),
 ("same_missing", ``!a b. buriNative$same a b = T ==>
    buriEqualityInductionModel$is_missing a = F ==>
    buriEqualityInductionModel$is_missing b = F``),
 ("same_found", ``!x s. buriNative$same x (buriEqualityInductionModel$found s) = T ==>
    buriEqualityInductionModel$is_missing x = F``),
 ("sort_tm", ``!t C. (buriEqualityInductionModel$is_missing (buriEqualityInductionModel$r_sort t C) = F ==>
    tm t = T) /\ (!ss. buriEqualityInductionModel$r_args t ss C = T ==>
    tms t = T)``),
 ("goal_ok", ``!C l r. buriEqualityInductionModel$r_goal C l r = T ==>
    kv C = T /\ tm l = T /\ tm r = T``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL EqualityInductionTrace.EqualityInductionTrace." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionTrace.EqualityInductionTrace." goals;
val _ = export_theory();
