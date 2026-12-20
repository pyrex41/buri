open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriEffectContractTheory buriEffectBigStepTheory buriDecodeFactsTheory buriOrderCallCorrectTheory buriOrderCallPassTheory buriOrderCallPreserveTheory buriSchemeBranchesTheory buriNativeTheory;
val _ = new_theory "buriSchemeCompose";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["op", "P", "gen", "source", "body", "N", "ext"];
Definition naive_let_def:
 naive_let x cv c =
   buriNative$L [buriNative$Symbol "let"; buriNative$L [buriNative$L [buriNative$Symbol x; cv]]; c]
End

Definition assert_contract_def:
 assert_contract (op:string -> value list -> computation) =
   ((!b st. op "kl:_scm.assert-boolean" [buriNative$Boolean b] st =
      buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean b)) st []) /\
    (!v st. (!b. v <> buriNative$Boolean b) ==>
      buriEffectBigStep$stops (op "kl:_scm.assert-boolean" [v] st)))
End

val goals = [
("keyword_neq", ``!f. ~MEM f buriDecodeFacts$keywords ==> "let*" <> f /\ "let" <> f``),
 ("bound_bind", ``!rho x v es. buriOrderCallPreserve$bound_args rho es ==> buriOrderCallPreserve$bound_args (buriNative$bind rho x v) es``),
 ("order_target", ``!gen N f args es st0 c st0' tr0.
   ~MEM f buriDecodeFacts$keywords ==>
   buriNative$decode (SUC N) (buriNative$L (buriNative$Symbol f::args)) = SOME (buriNative$Call f es) ==> EVERY buriOrderCallPreserve$no_lambda args ==>
   buriEffectBigStep$evapp buriOrderCallPass$P (buriOrderCallPass$op gen) "kl:_scm.order-call"
     [buriNative$L (buriNative$Symbol f::args)] st0 (buriObserverEffects$Out (buriNative$Returned c) st0' tr0) ==>
   buriOrderCallPass$shaped f c /\
   ?target. buriOrderCallPreserve$DOrd f [] es target /\ buriNative$decode (SUC (SUC N)) c = SOME target /\ buriOrderCallPreserve$target_shape f N c target``),
 ("order_then_merge_preserves", ``!cexp ordc ext ys1 ys2 gen N f args es x cv a st0 c st0' tr0.
   ~MEM f buriDecodeFacts$keywords ==>
   buriNative$decode (SUC N) (buriNative$L (buriNative$Symbol f::args)) = SOME (buriNative$Call f es) ==> EVERY buriOrderCallPreserve$no_lambda args ==>
   buriNative$decode (SUC N) cv = SOME a ==>
   buriEffectBigStep$evapp buriOrderCallPass$P (buriOrderCallPass$op gen) "kl:_scm.order-call"
     [buriNative$L (buriNative$Symbol f::args)] st0 (buriObserverEffects$Out (buriNative$Returned c) st0' tr0) ==>
   ?merged target.
     buriSchemeBranches$returns cexp ordc ext ys1 ys2 "kl:_scm.merge-nested-lets" [naive_let x cv c] merged /\
     buriNative$decode (SUC (SUC (SUC N))) (naive_let x cv (buriNative$L (buriNative$Symbol f::args))) = SOME (buriNative$Let x a (buriNative$Call f es)) /\
     buriNative$decode (SUC (SUC N)) merged = SOME target /\
     (!p op rho st out. buriOrderCallPreserve$bound_args rho es ==>
       (buriEffectBigStep$ev p op rho (buriNative$Let x a (buriNative$Call f es)) st out <=> buriEffectBigStep$ev p op rho target st out))``),
 ("emit_let_success", ``!cexp ordc ext ys1 ys2 x v b s st m st1 tr1.
   buriEffectBigStep$evapp buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     "kl:_scm.emit-let" [x;v;b;s] st (buriObserverEffects$Out (buriNative$Returned m) st1 tr1) ==>
   ?cv s1 e1 cb e2. cexp v s st = buriObserverEffects$Out (buriNative$Returned cv) s1 e1 /\
     cexp b (buriNative$Pair x s) s1 = buriObserverEffects$Out (buriNative$Returned cb) st1 e2 /\
     tr1 = e1 ++ e2 /\ m = buriNative$L [buriNative$Symbol "let"; buriNative$L [buriNative$L [x;cv]];cb]``),
 ("let_clause_preserves", ``!cexp ordc ext ys1 ys2 gen N f args es x v b s a st m st1 tr1 r st2 tr2.
   ~MEM f buriDecodeFacts$keywords ==>
   buriNative$decode (SUC N) (buriNative$L (buriNative$Symbol f::args)) = SOME (buriNative$Call f es) ==> EVERY buriOrderCallPreserve$no_lambda args ==>
   (!st' cv st'' tr. cexp v s st' = buriObserverEffects$Out (buriNative$Returned cv) st'' tr ==> buriNative$decode (SUC N) cv = SOME a) ==>
   (!st' cb st'' tr. cexp b (buriNative$Pair (buriNative$Symbol x) s) st' = buriObserverEffects$Out (buriNative$Returned cb) st'' tr ==>
     ?st0 st0' tr0. buriEffectBigStep$evapp buriOrderCallPass$P (buriOrderCallPass$op gen) "kl:_scm.order-call"
       [buriNative$L (buriNative$Symbol f::args)] st0 (buriObserverEffects$Out (buriNative$Returned cb) st0' tr0)) ==>
   buriEffectBigStep$evapp buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     "kl:_scm.emit-let" [buriNative$Symbol x;v;b;s] st (buriObserverEffects$Out (buriNative$Returned m) st1 tr1) ==>
   buriEffectBigStep$evapp buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     "kl:_scm.merge-nested-lets" [m] st1 (buriObserverEffects$Out (buriNative$Returned r) st2 tr2) ==>
   ?target. buriNative$decode (SUC (SUC N)) r = SOME target /\ st2 = st1 /\ tr2 = [] /\
     (!p op rho st out. buriOrderCallPreserve$bound_args rho es ==>
       (buriEffectBigStep$ev p op rho (buriNative$Let x a (buriNative$Call f es)) st out <=> buriEffectBigStep$ev p op rho target st out))``),
 ("world_assert_contract", ``!cexp ordc ext ys1 ys2.
   assert_contract (buriSchemeBranches$op cexp ordc ext ys1 ys2)``),
 ("strict_if", ``!p op rho c a b st out. p "kl:_scm.assert-boolean" = NONE ==> assert_contract op ==>
   (buriEffectBigStep$ev p op rho (buriNative$If (buriNative$Call "kl:_scm.assert-boolean" [c]) a b) st out <=>
    (?bv s1 e1 o2. buriEffectBigStep$ev p op rho c st (buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean bv)) s1 e1) /\
       buriEffectBigStep$ev p op rho (if bv then a else b) s1 o2 /\ out = buriEffectBigStep$after e1 o2) \/
    (?v s1 e1. (!bb. v <> buriNative$Boolean bb) /\ buriEffectBigStep$ev p op rho c st (buriObserverEffects$Out (buriNative$Returned v) s1 e1) /\
       buriEffectContract$completed out /\ out = buriEffectBigStep$after e1 (op "kl:_scm.assert-boolean" [v] s1)) \/
    (buriEffectBigStep$ev p op rho c st out /\ buriEffectBigStep$stops out))``),
("elements_inv", ``!v xs. buriNative$elements v = SOME xs ==> v = L xs``),
 ("dcases_cons", ``!d c cs. buriDecodeFacts$dcases d (c::cs) =
   (case buriNative$elements c of
      SOME [Boolean T;b] => (case cs of [] => d b | _ => NONE)
    | SOME [test;b] =>
        (case (d test,d b,buriDecodeFacts$dcases d cs) of
           (SOME a,SOME body,SOME rest) => SOME (If a body rest)
         | _ => NONE)
    | _ => NONE)``),
 ("dcases_no_true", ``!d cs. (!b. ~MEM (L [Boolean T;b]) cs) ==>
    buriDecodeFacts$dcases d cs = NONE``),
 ("cond_without_true_unread", ``!n clauses. (!b. ~MEM (L [Boolean T;b]) clauses) ==>
    buriNative$decode n (Pair (Symbol "cond") (L clauses)) = NONE``),
 ("eqv_exact_agrees", ``!n m.
    buriNative$primitive "eqv?" [Integer n;Integer m] = SOME (Boolean (n = m)) /\
    buriSchemeBranches$kleq (Integer n) (Integer m) = SOME (n = m)``),
 ("eqv_mixed_unmodelled", ``!n t.
    buriNative$primitive "eqv?" [Integer n;Inexact t] = NONE /\
    buriSchemeBranches$kleq (Integer n) (Inexact t) = NONE``),
 ("eqv_not_keyword", ``~MEM "eqv?" buriDecodeFacts$keywords``),
 ("numeric_equality_preserves", ``!cexp ordc ext ys1 ys2 gen N v1 v2 s u1 u2 d1 d2 st r st' tr.
   buriSchemeBranches$pure_answer ext "kl:_scm.unbound-symbol?" [v1;s] (Boolean u1) ==>
   buriSchemeBranches$pure_answer ext "kl:_scm.unbound-symbol?" [v2;s] (Boolean u2) ==>
   (((u1 \/ u2) \/ buriSchemeBranches$is_fail v1) \/ buriSchemeBranches$is_fail v2) = F ==>
   (buriNative$numeric v1 \/ buriNative$numeric v2) = T ==>
   (!c st res. ordc c st = res ==> buriEffectContract$completed res ==>
     buriEffectBigStep$evapp buriOrderCallPass$P (buriOrderCallPass$op gen) "kl:_scm.order-call" [c] st res) ==>
   (!st' c st'' t. cexp v1 s st' = Out (Returned c) st'' t ==>
     buriNative$decode N c = SOME d1 /\ buriOrderCallPreserve$no_lambda c) ==>
   (!st' c st'' t. cexp v2 s st' = Out (Returned c) st'' t ==>
     buriNative$decode N c = SOME d2 /\ buriOrderCallPreserve$no_lambda c) ==>
   buriEffectBigStep$evapp buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     "kl:_scm.emit-equality-check" [v1;v2;s] st (Out (Returned r) st' tr) ==>
   ?target. buriNative$decode (SUC (SUC N)) r = SOME target /\
     (!p op rho st out. buriOrderCallPreserve$bound_args rho [d1;d2] ==>
       (buriEffectBigStep$ev p op rho (Call "eqv?" [d1;d2]) st out <=>
        buriEffectBigStep$ev p op rho target st out))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SchemeCompose.SchemeCompose." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SchemeCompose.SchemeCompose." goals;
val _ = export_theory();
