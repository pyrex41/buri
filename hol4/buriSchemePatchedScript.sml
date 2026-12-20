open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriEffectContractTheory buriEffectBigStepTheory buriDecodeFactsTheory buriCallRefinementTheory buriOrderCallInputTheory buriOrderCallPassTheory buriOrderCallPreserveTheory buriCompilerBranchesPatchedInputTheory buriKernelElementInputTheory buriSchemeBranchesTheory buriSchemeComposeTheory buriNativeTheory;
val _ = new_theory "buriSchemePatched";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["linked", "P", "op", "returns", "source", "body", "ys1", "ys2", "yields_b", "force_spec", "ext"];
val _ = List.app (ignore o hide) ["linked", "P", "op", "returns", "is_btrue", "yields_b", "force_spec"];

Definition linked_def:
 linked = buriCompilerBranchesPatchedInput$compiler_branches_patched_program ++
   FIRSTN 1 buriOrderCallInput$order_call_program ++
   buriKernelElementInput$kernel_element_program
End

Definition P_def:
 P name = buriNative$lookup linked (buriSchemeBranches$link name)
End

Definition op_def:
 op cexp ordc ext ys1 ys2 = buriSchemeBranches$op cexp ordc ext ys1 ys2
End

Definition returns_def:
 returns cexp ordc ext ys1 ys2 f vs v =
   (!st. buriEffectBigStep$evapp P (op cexp ordc ext ys1 ys2) f vs st
           (buriObserverEffects$Out (buriNative$Returned v) st []))
End

Definition is_btrue_def:
 is_btrue v = (case v of buriNative$Boolean y => (T = y) | _ => F)
End

Definition yields_b_def:
 yields_b ys1 ys2 = buriSchemeBranches$yields_b ys1 ys2
End

Definition force_spec_def:
 force_spec ys1 ys2 = buriSchemeBranches$force_spec ys1 ys2
End

Definition err_form_def:
 err_form = buriNative$L [buriNative$Symbol "simple-error"; buriNative$Text "condition failure"]
End

Definition pclauses_spec_def:
 (pclauses_spec (cexp:buriNative$value -> buriNative$value -> computation)
                (ext:string -> buriNative$value list -> computation) ys1 ys2 buriNative$Nil s =
    buriObserverEffects$bind (cexp err_form s) (λe.
      buriObserverEffects$ret (buriNative$L [buriNative$L [buriNative$Boolean T;e]]))) /\
 (pclauses_spec cexp ext ys1 ys2
    (buriNative$Pair (buriNative$Pair t (buriNative$Pair b buriNative$Nil)) rest) s =
    if is_btrue t /\ buriSchemeBranches$is_nil rest then
      buriObserverEffects$bind (cexp b s) (λcb.
        buriObserverEffects$ret (buriNative$L [buriNative$L [buriNative$Boolean T;cb]]))
    else
      buriObserverEffects$bind (cexp (force_spec ys1 ys2 t) s) (λct.
      buriObserverEffects$bind (cexp b s) (λcb.
      buriObserverEffects$bind (pclauses_spec cexp ext ys1 ys2 rest s) (λcr.
        buriObserverEffects$ret (buriNative$Pair (buriNative$L [ct;cb]) cr))))) /\
 (pclauses_spec cexp ext ys1 ys2 _ s =
    ext "kl:shen.f-error" [buriNative$Symbol "_scm.emit-cond-clauses"])
End

Definition wf_tail_def:
 wf_tail tl = (case tl of buriNative$Pair _ buriNative$Nil => T | _ => F)
End

Definition no_true_def:
 (no_true buriNative$Nil = T) /\
 (no_true (buriNative$Pair (buriNative$Pair t (buriNative$Pair _ buriNative$Nil)) rest) =
    (t <> buriNative$Boolean T /\ no_true rest)) /\
 (no_true _ = F)
End

Definition produced_def:
 produced (m:computation) v =
   (?st1 st2 tr. m st1 = buriObserverEffects$Out (buriNative$Returned v) st2 tr)
End

Definition compiled_clause_def:
 compiled_clause (cexp:buriNative$value -> buriNative$value -> computation) ys1 ys2 s c =
   (?t ct cb b. c = buriNative$L [ct;cb] /\ t <> buriNative$Boolean T /\
      produced (cexp (force_spec ys1 ys2 t) s) ct /\ produced (cexp b s) cb)
End

Definition peq_spec_def:
 peq_spec cexp ordc (ext:string -> buriNative$value list -> computation) u1 u2 v1 v2 s =
   if u1 \/ u2 \/ buriSchemeBranches$is_fail v1 \/ buriSchemeBranches$is_fail v2 then
     buriSchemeBranches$eq_call cexp ordc "eq?" v1 v2 s
   else if buriNative$numeric v1 \/ buriNative$numeric v2 then
     buriObserverEffects$bind (ext "kl:_scm.prefix-op" [buriNative$Symbol "="]) (λh.
     buriObserverEffects$bind (cexp v1 s) (λc1.
     buriObserverEffects$bind (cexp v2 s) (λc2.
       ordc (buriNative$Pair h (buriNative$L [c1;c2])))))
   else if buriSchemeBranches$is_text v1 \/ buriSchemeBranches$is_text v2 then
     buriSchemeBranches$eq_call cexp ordc "equal?" v1 v2 s
   else if buriSchemeBranches$is_nil v1 then buriSchemeBranches$null_call cexp v2 s
   else if buriSchemeBranches$is_nil v2 then buriSchemeBranches$null_call cexp v1 s
   else buriObserverEffects$bind (ext "kl:_scm.native-mode" []) (λm.
     ext "kl:_scm.emit-static-application-fallback" [m;buriNative$Symbol "=";buriNative$L [v1;v2];s])
End

Inductive falls:
 (!e. falls e e) /\
 (!c b r e. falls r e ==> falls (buriNative$If c b r) e)
End

val goals = [
("returns_def", ``!cexp ordc ext ys1 ys2 f vs d v.
   buriSchemePatched$P f = SOME d ==> LENGTH (buriNative$params d) = LENGTH vs ==>
   buriEffectBigStep$yields buriSchemePatched$P (buriSchemePatched$op cexp ordc ext ys1 ys2)
     (buriNative$arguments (buriNative$params d) vs) (buriNative$body d) v ==>
   buriSchemePatched$returns cexp ordc ext ys1 ys2 f vs v``),
 ("returns_prim", ``!cexp ordc ext ys1 ys2 f vs v.
   buriSchemePatched$P f = NONE ==>
   (!st. buriSchemePatched$op cexp ordc ext ys1 ys2 f vs st = Out (Returned v) st []) ==>
   buriSchemePatched$returns cexp ordc ext ys1 ys2 f vs v``),
 ("yields_call_returns", ``!cexp ordc ext ys1 ys2 rho f es vs v.
   LIST_REL (buriEffectBigStep$yields buriSchemePatched$P
     (buriSchemePatched$op cexp ordc ext ys1 ys2) rho) es vs ==>
   buriSchemePatched$returns cexp ordc ext ys1 ys2 f vs v ==>
   buriEffectBigStep$yields buriSchemePatched$P (buriSchemePatched$op cexp ordc ext ys1 ys2)
     rho (buriNative$Call f es) v``),
 ("op_kleq", ``!cexp ordc ext ys1 ys2 a b r st.
   buriSchemeBranches$kleq a b = SOME r ==>
   buriSchemePatched$op cexp ordc ext ys1 ys2 "kl:=" [a;b] st = Out (Returned (Boolean r)) st []``),
 ("op_eq_symbol", ``!cexp ordc ext ys1 ys2 s h st.
   buriSchemePatched$op cexp ordc ext ys1 ys2 "eq?" [Symbol s;h] st =
   Out (Returned (Boolean (buriSchemeBranches$head_is s h))) st []``),
 ("kleq_true", ``!v. buriSchemeBranches$kleq (Boolean T) v = SOME (is_btrue v)``),
 ("op_null", ``!cexp ordc ext ys1 ys2 v st.
   buriSchemePatched$op cexp ordc ext ys1 ys2 "null?" [v] st =
   Out (Returned (Boolean (buriSchemeBranches$is_nil v))) st []``),
 ("is_btrue_true", ``!v. is_btrue v = T ==> v = Boolean T``),
("kernel_element_returns", ``!cexp ordc ext ys1 ys2 x ys.
   returns cexp ordc ext ys1 ys2 "kl:buri.kernel.element?" [x; L (MAP Symbol ys)]
     (Boolean (buriSchemeBranches$member x ys))``),
 ("element_returns", ``!cexp ordc ext ys1 ys2 x ys.
   returns cexp ordc ext ys1 ys2 "kl:element?" [x; L (MAP Symbol ys)]
     (Boolean (buriSchemeBranches$member x ys))``),
 ("yields_returns", ``!cexp ordc ext ys1 ys2 v.
   returns cexp ordc ext ys1 ys2 "kl:_scm.yields-boolean?" [v] (Boolean (yields_b ys1 ys2 v))``),
 ("force_returns", ``!cexp ordc ext ys1 ys2 v.
   returns cexp ordc ext ys1 ys2 "kl:_scm.force-boolean" [v] (force_spec ys1 ys2 v)``),
 ("cell_malformed", ``!cexp ordc ext ys1 ys2 t tl rest s.
   ~wf_tail tl ==>
   buriSchemeBranches$denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond-clauses"
     [Pair (Pair t tl) rest;s] (pclauses_spec cexp ext ys1 ys2 (Pair (Pair t tl) rest) s)``),
 ("cell_wf", ``!cexp ordc ext ys1 ys2 t b rest s.
   buriSchemeBranches$denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond-clauses"
     [rest;s] (pclauses_spec cexp ext ys1 ys2 rest s) ==>
   buriSchemeBranches$denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond-clauses"
     [Pair (Pair t (Pair b Nil)) rest;s]
     (pclauses_spec cexp ext ys1 ys2 (Pair (Pair t (Pair b Nil)) rest) s)``),
 ("patched_emit_cond_clauses_exact", ``!cexp ordc ext ys1 ys2 cs s.
   buriSchemeBranches$denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond-clauses"
     [cs;s] (pclauses_spec cexp ext ys1 ys2 cs s)``),
 ("patched_emit_cond_exact", ``!cexp ordc ext ys1 ys2 cs s.
   buriSchemeBranches$denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond"
     [cs;s] (buriObserverEffects$bind (pclauses_spec cexp ext ys1 ys2 cs s)
       (λr. buriObserverEffects$ret (Pair (Symbol "cond") r)))``),
("pclauses_no_true", ``!cexp ext ys1 ys2 cs s st r st' tr. no_true cs ==>
 pclauses_spec cexp ext ys1 ys2 cs s st = Out (Returned r) st' tr ==>
 ?pre fin. r = buriNative$L (pre ++ [buriNative$L [Boolean T; fin]]) /\ produced (cexp err_form s) fin /\
  EVERY (compiled_clause cexp ys1 ys2 s) pre``),
 ("patched_cond_no_true", ``!cexp ordc ext ys1 ys2 cs s st r st' tr. no_true cs ==>
 evapp P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond" [cs; s] st (Out (Returned r) st' tr) ==>
 ?pre fin. r = buriNative$L (Symbol "cond" :: (pre ++ [buriNative$L [Boolean T; fin]])) /\
  produced (cexp err_form s) fin /\ EVERY (compiled_clause cexp ys1 ys2 s) pre``),
 ("patched_emit_equality_exact", ``!cexp ordc ext ys1 ys2 v1 v2 s u1 u2.
 buriSchemeBranches$pure_answer ext "kl:_scm.unbound-symbol?" [v1; s] (Boolean u1) ==>
 buriSchemeBranches$pure_answer ext "kl:_scm.unbound-symbol?" [v2; s] (Boolean u2) ==>
 buriSchemeBranches$denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-equality-check" [v1; v2; s] (peq_spec cexp ordc ext u1 u2 v1 v2 s)``),
 ("dcases_tail", ``!N pre fin E.
 EVERY (λc. ?ct cb ect ecb. c = buriNative$L [ct; cb] /\ ct <> Boolean T /\
   buriNative$decode N ct = SOME ect /\ buriNative$decode N cb = SOME ecb) pre ==>
 buriNative$decode N fin = SOME E ==>
 ?tgt. buriDecodeFacts$dcases (buriNative$decode N) (pre ++ [buriNative$L [Boolean T; fin]]) = SOME tgt /\ falls tgt E``),
 ("patched_cond_reads", ``!cexp ordc ext ys1 ys2 cs s st r st' tr N E. no_true cs ==>
 evapp P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond" [cs; s] st (Out (Returned r) st' tr) ==>
 (!t ct. t <> Boolean T ==> produced (cexp (force_spec ys1 ys2 t) s) ct ==>
    ct <> Boolean T /\ ?e. buriNative$decode N ct = SOME e) ==>
 (!b cb. produced (cexp b s) cb ==> ?e. buriNative$decode N cb = SOME e) ==>
 (!fin. produced (cexp err_form s) fin ==> buriNative$decode N fin = SOME E) ==>
 ?tgt. buriNative$decode (SUC N) r = SOME tgt /\ falls tgt E``),
 ("kleq_not_keyword", ``~MEM "kl:=" buriDecodeFacts$keywords``),
 ("patched_numeric_equality_is_kleq", ``!cexp ordc ext ys1 ys2 gen N v1 v2 s u1 u2 d1 d2 st r st' tr.
 buriSchemeBranches$pure_answer ext "kl:_scm.unbound-symbol?" [v1; s] (Boolean u1) ==>
 buriSchemeBranches$pure_answer ext "kl:_scm.unbound-symbol?" [v2; s] (Boolean u2) ==>
 buriSchemeBranches$pure_answer ext "kl:_scm.prefix-op" [Symbol "="] (Symbol "kl:=") ==>
 (u1 \/ u2 \/ buriSchemeBranches$is_fail v1 \/ buriSchemeBranches$is_fail v2) = F ==> (buriNative$numeric v1 \/ buriNative$numeric v2) = T ==>
 (!c st res. ordc c st = res ==> completed res ==> evapp buriOrderCallPass$P (buriOrderCallPass$op gen) "kl:_scm.order-call" [c] st res) ==>
 (!st' c st'' t. cexp v1 s st' = Out (Returned c) st'' t ==> buriNative$decode N c = SOME d1 /\ buriOrderCallPreserve$no_lambda c) ==>
 (!st' c st'' t. cexp v2 s st' = Out (Returned c) st'' t ==> buriNative$decode N c = SOME d2 /\ buriOrderCallPreserve$no_lambda c) ==>
 evapp P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-equality-check" [v1; v2; s] st (Out (Returned r) st' tr) ==>
 ?target. buriNative$decode (SUC (SUC N)) r = SOME target /\
  !p operation rho st out. buriOrderCallPreserve$bound_args rho [d1; d2] ==>
   (ev p operation rho (buriNative$Call "kl:=" [d1; d2]) st out <=> ev p operation rho target st out)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL SchemePatched.SchemePatched." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SchemePatched.SchemePatched." goals;
val _ = export_theory();
