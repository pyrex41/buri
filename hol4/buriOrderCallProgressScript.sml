open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriEffectContractTheory buriEffectBigStepTheory buriDecodeFactsTheory buriOrderCallCorrectTheory buriOrderCallPassTheory buriOrderCallPreserveTheory buriSchemeBranchesTheory buriSchemeComposeTheory buriNativeTheory;
val _ = new_theory "buriOrderCallProgress";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P", "op", "counter", "gname", "syms", "body", "source", "ext"];
val _ = List.app (ignore o hide) ["P","op"];

Definition gname_def:
 gname (z:int) = "arg" ++ buriNative$spelling z
End

Definition counter_def:
 counter st =
   case st of
     buriNative$Integer z =>
       buriObserverEffects$Out (buriNative$Returned (buriNative$Symbol (gname (z + 1))))
         (buriNative$Integer (z + 1)) []
   | _ => buriObserverEffects$Out buriNative$Unsupported st []
End

Definition syms_def:
 (syms (buriNative$Symbol s) = [s]) /\
 (syms (buriNative$Pair a b) = syms a ++ syms b) /\
 (syms _ = [])
End

Definition P_def:
 P = buriOrderCallPass$P
End

Definition op_def:
 op = buriOrderCallPass$op counter
End

val goals = [
("spelling_inj", ``!a b. buriNative$spelling a = buriNative$spelling b ==> a = b``),
 ("gname_inj", ``!a b. gname a = gname b ==> a = b``),
 ("occ_in", ``!name v. buriOrderCallCorrect$occurrences name v <> 0 ==> MEM name (syms v)``),
 ("nodup_map_inj", ``!(f:num -> string) l.
   (!x y. f x = f y ==> x = y) ==> ALL_DISTINCT l ==> ALL_DISTINCT (MAP f l)``),
 ("forallb_false_witness", ``!(f:'a -> bool) l.
   EVERY f l = F ==> ?x. MEM x l /\ f x = F``),
 ("absent_candidate", ``!u z. ?d. d <= LENGTH (syms u) /\
   buriOrderCallCorrect$occurrences (gname (z + &(SUC d))) u = 0``),
 ("ev_let_state", ``!p op rho s a b st v s1 out.
   buriEffectBigStep$ev p op rho a st (buriObserverEffects$Out (buriNative$Returned v) s1 []) ==>
   buriEffectBigStep$ev p op (buriNative$bind rho s v) b s1 out ==>
   buriEffectBigStep$ev p op rho (buriNative$Let s a b) st out``),
 ("ev_let_state_inv", ``!p op rho s a b st v s1 out.
   buriEffectBigStep$ev p op rho a st (buriObserverEffects$Out (buriNative$Returned v) s1 []) ==>
   buriEffectBigStep$ev p op rho (buriNative$Let s a b) st out ==>
   buriEffectBigStep$ev p op (buriNative$bind rho s v) b s1 out``),
("ev_focus_state", ``!p op rho f pre a post vpre vpost st v s1 out.
    LIST_REL (yields p op rho) pre vpre ==> LIST_REL (yields p op rho) post vpost ==>
    ev p op rho a st (Out (Returned v) s1 []) ==>
    evapp p op f (vpre ++ (v::vpost)) s1 out ==>
    ev p op rho (Call f (pre ++ (a::post))) st out``),
 ("evapp_prim", ``!p op f vs st v. p f = NONE ==> op f vs st = Out (Returned v) st [] ==>
    evapp p op f vs st (Out (Returned v) st [])``),
 ("gensym_ev", ``!rho z.
    ev P op rho (Call "kl:gensym" [Lit (Symbol "arg")]) (Integer z)
      (Out (Returned (Symbol (gname (z + 1)))) (Integer (z + 1)) [])``),
 ("fresh_step", ``!u z out.
    evapp P op "kl:_scm.fresh-call-variable" [u] (Integer z) out <=>
    (if buriOrderCallCorrect$occurrences (gname (z + 1)) u = 0
     then out = Out (Returned (Symbol (gname (z + 1)))) (Integer (z + 1)) []
     else evapp P op "kl:_scm.fresh-call-variable" [u] (Integer (z + 1)) out)``),
 ("fresh_progress", ``!u z. ?j.
    (1 <= j /\ j <= &(SUC (LENGTH (syms u)))) /\
    buriOrderCallCorrect$occurrences (gname (z + j)) u = 0 /\
    evapp P op "kl:_scm.fresh-call-variable" [u] (Integer z)
      (Out (Returned (Symbol (gname (z + j)))) (Integer (z + j)) [])``),
 ("inputs_progress", ``!f. ("let*" = f) = F ==> ("let" = f) = F ==>
    !xs r u z. buriOrderCallPass$bottom f r xs ==>
    ?c z'. evapp P op "kl:_scm.order-call-inputs" [L xs; L r; u] (Integer z)
      (Out (Returned c) (Integer z') [])``),
 ("order_call_progress", ``!f args z. ~MEM f buriDecodeFacts$keywords ==>
    ?c z'. evapp P op "kl:_scm.order-call" [L (Symbol f::args)] (Integer z)
      (Out (Returned c) (Integer z') [])``),
 ("order_call_preserves_total", ``!N f args es z.
    ~MEM f buriDecodeFacts$keywords ==>
    decode (SUC N) (L (Symbol f::args)) = SOME (Call f es) ==>
    EVERY buriOrderCallPreserve$no_lambda args ==>
    ?c z'. evapp P op "kl:_scm.order-call" [L (Symbol f::args)] (Integer z)
      (Out (Returned c) (Integer z') []) /\
    ?target. decode (SUC (SUC N)) c = SOME target /\
    !p op' rho st out. buriOrderCallPreserve$bound_args rho es ==>
      (ev p op' rho (Call f es) st out <=> ev p op' rho target st out)``),
 ("order_then_merge_total", ``!cexp ordc ext ys1 ys2 N f args es x cv a z.
    ~MEM f buriDecodeFacts$keywords ==>
    decode (SUC N) (L (Symbol f::args)) = SOME (Call f es) ==>
    EVERY buriOrderCallPreserve$no_lambda args ==> decode (SUC N) cv = SOME a ==>
    ?c z' merged target.
      evapp P op "kl:_scm.order-call" [L (Symbol f::args)] (Integer z)
        (Out (Returned c) (Integer z') []) /\
      buriSchemeBranches$returns cexp ordc ext ys1 ys2 "kl:_scm.merge-nested-lets"
        [buriSchemeCompose$naive_let x cv c] merged /\
      decode (SUC (SUC (SUC N))) (buriSchemeCompose$naive_let x cv (L (Symbol f::args))) =
        SOME (Let x a (Call f es)) /\
      decode (SUC (SUC N)) merged = SOME target /\
      !p op' rho st out. buriOrderCallPreserve$bound_args rho es ==>
        (ev p op' rho (Let x a (Call f es)) st out <=> ev p op' rho target st out)``),
 ("let_clause_total", ``!cexp ordc ext ys1 ys2 N f args es x v b s a st cv z e1.
    ~MEM f buriDecodeFacts$keywords ==>
    decode (SUC N) (L (Symbol f::args)) = SOME (Call f es) ==>
    EVERY buriOrderCallPreserve$no_lambda args ==>
    cexp v s st = Out (Returned cv) (Integer z) e1 ==> decode (SUC N) cv = SOME a ==>
    (!st'. evapp P op "kl:_scm.order-call" [L (Symbol f::args)] st'
      (cexp b (Pair (Symbol x) s) st')) ==>
    ?m z' r target.
      evapp buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
        "kl:_scm.emit-let" [Symbol x;v;b;s] st (Out (Returned m) (Integer z') e1) /\
      evapp buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
        "kl:_scm.merge-nested-lets" [m] (Integer z') (Out (Returned r) (Integer z') []) /\
      decode (SUC (SUC N)) r = SOME target /\
      !p op' rho st out. buriOrderCallPreserve$bound_args rho es ==>
        (ev p op' rho (Let x a (Call f es)) st out <=> ev p op' rho target st out)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL OrderCallProgress.OrderCallProgress." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "OrderCallProgress.OrderCallProgress." goals;
val _ = export_theory();
