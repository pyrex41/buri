open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriEffectContractTheory buriEffectBigStepTheory buriCallRefinementTheory buriOrderCallInputTheory buriOrderCallPassTheory buriCompilerBranchesInputTheory buriKernelElementInputTheory buriNativeTheory;
val _ = new_theory "buriSchemeBranches";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P","op","linked","link","returns","member","is_nil","is_text","ext"];
Definition denotes_def:
 denotes p op rho e (m:computation) =
   (!st out. buriEffectBigStep$ev p op rho e st out <=>
     buriEffectContract$completed out /\ m st = out)
End
Definition denotes_app_def:
 denotes_app p op f vs (m:computation) =
   (!st out. buriEffectBigStep$evapp p op f vs st out <=>
     buriEffectContract$completed out /\ m st = out)
End
Definition same_comp_def:
 same_comp (m:computation) (m':computation) = (!st. m st = m' st)
End
Definition seq_args_def:
 (seq_args ([]:computation list) (k:value list -> computation) = k []) /\
 (seq_args (m::ms) k =
   buriObserverEffects$bind m (λv. seq_args ms (λvs. k (v::vs))))
End

Definition linked_def:
 linked = buriCompilerBranchesInput$compiler_branches_program ++
   FIRSTN 1 buriOrderCallInput$order_call_program ++
   buriKernelElementInput$kernel_element_program
End
Definition link_def:
 link name = if name = "kl:element?" then "kl:buri.kernel.element?" else name
End
Definition P_def:
 P name = buriNative$lookup linked (link name)
End

Definition kleq_def:
 (kleq (buriNative$Integer n) b =
   case b of
     buriNative$Integer m => SOME (n = m)
   | buriNative$Fraction _ _ => NONE
   | buriNative$Inexact _ => NONE
   | _ => SOME F) /\
 (kleq (buriNative$Fraction _ _) b = if buriNative$numeric b then NONE else SOME F) /\
 (kleq (buriNative$Inexact _) b = if buriNative$numeric b then NONE else SOME F) /\
 (kleq (buriNative$Pair a1 a2) (buriNative$Pair b1 b2) =
   case kleq a1 b1 of SOME T => kleq a2 b2 | r => r) /\
 (kleq (buriNative$Pair _ _) _ = SOME F) /\
 (kleq (buriNative$Text s) b = SOME (case b of buriNative$Text t => s = t | _ => F)) /\
 (kleq (buriNative$Symbol s) b = SOME (case b of buriNative$Symbol t => s = t | _ => F)) /\
 (kleq buriNative$Nil b = SOME (case b of buriNative$Nil => T | _ => F)) /\
 (kleq (buriNative$Boolean x) b = SOME (case b of buriNative$Boolean y => x = y | _ => F)) /\
 (kleq (buriNative$Character c) b = SOME (case b of buriNative$Character d => c = d | _ => F)) /\
 (kleq (buriNative$Handle n) b = SOME (case b of buriNative$Handle m => n = m | _ => F))
End

Definition op_def:
 op cexp ordc ext ys1 ys2 name args st =
   (case (name,args) of
      ("kl:_scm.compile-expression",[x;s]) => cexp x s st
    | ("kl:_scm.order-call",[c]) => ordc c st
    | ("kl:global/_scm.*yields-boolean1*",[]) =>
        buriObserverEffects$Out (buriNative$Returned (buriNative$L (MAP buriNative$Symbol ys1))) st []
    | ("kl:global/_scm.*yields-boolean2*",[]) =>
        buriObserverEffects$Out (buriNative$Returned (buriNative$L (MAP buriNative$Symbol ys2))) st []
    | ("kl:=",[a;b]) =>
        (case kleq a b of
           SOME r => buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean r)) st []
         | NONE => buriObserverEffects$Out buriNative$Unsupported st [])
    | ("kl:_scm.assert-boolean",[buriNative$Boolean b]) =>
        buriObserverEffects$Out (buriNative$Returned (buriNative$Boolean b)) st []
    | ("kl:_scm.assert-boolean",[v]) =>
        buriObserverEffects$Out (buriNative$Raised (buriNative$Symbol "_scm.assert-boolean") v) st []
    | _ => if TAKE 3 name = "kl:" then ext name args st
           else buriObserverEffects$Out (buriNative$external name args) st [])
End

Definition returns_def:
 returns cexp ordc ext ys1 ys2 f vs v =
   (!st. buriEffectBigStep$evapp P (op cexp ordc ext ys1 ys2) f vs st
           (buriObserverEffects$Out (buriNative$Returned v) st []))
End

Definition name_is_def:
 name_is t x = (case x of buriNative$Symbol s => s = t | _ => F)
End

Definition head_is_def:
 head_is t x = (case x of buriNative$Symbol s => t = s | _ => F)
End

Definition is_fail_def:
 is_fail v =
   (case v of
      buriNative$Pair b1 b2 =>
        (case b1 of buriNative$Symbol t => "fail" = t | _ => F) /\
        (case b2 of buriNative$Nil => T | _ => F)
    | _ => F)
End

Definition member_def:
 member x ys = EXISTS (\t. name_is t x) ys
End

Definition emit_let_spec_def:
 emit_let_spec (cexp:buriNative$value -> buriNative$value -> computation) x v b s =
   buriObserverEffects$bind (cexp v s) (\cv.
     buriObserverEffects$bind (cexp b (buriNative$Pair x s)) (\cb.
       buriObserverEffects$ret (buriNative$L [buriNative$Symbol "let";
         buriNative$L [buriNative$L [x;cv]];cb])))
End

Definition is_text_def:
 is_text v = (case v of buriNative$Text _ => T | _ => F)
End

Definition is_nil_def:
 is_nil v = (case v of buriNative$Nil => T | _ => F)
End

Definition eq_call_def:
 eq_call (cexp:buriNative$value -> buriNative$value -> computation)
         (ordc:buriNative$value -> computation) opn v1 v2 s =
   buriObserverEffects$bind (cexp v1 s) (\c1.
     buriObserverEffects$bind (cexp v2 s) (\c2.
       ordc (buriNative$L [buriNative$Symbol opn;c1;c2])))
End

Definition null_call_def:
 null_call (cexp:buriNative$value -> buriNative$value -> computation) v s =
   buriObserverEffects$bind (cexp v s) (\c.
     buriObserverEffects$ret (buriNative$L [buriNative$Symbol "null?";c]))
End

Definition emit_eq_spec_def:
 emit_eq_spec cexp ordc (ext:string -> buriNative$value list -> computation) u1 u2 v1 v2 s =
   if u1 \/ u2 \/ is_fail v1 \/ is_fail v2 then eq_call cexp ordc "eq?" v1 v2 s
   else if buriNative$numeric v1 \/ buriNative$numeric v2 then eq_call cexp ordc "eqv?" v1 v2 s
   else if is_text v1 \/ is_text v2 then eq_call cexp ordc "equal?" v1 v2 s
   else if is_nil v1 then null_call cexp v2 s
   else if is_nil v2 then null_call cexp v1 s
   else buriObserverEffects$bind (ext "kl:_scm.native-mode" []) (\m.
     ext "kl:_scm.emit-static-application-fallback"
       [m;buriNative$Symbol "=";buriNative$L [v1;v2];s])
End

Definition pure_answer_def:
 pure_answer (ext:string -> buriNative$value list -> computation) f vs v =
   (!st. ext f vs st = buriObserverEffects$Out (buriNative$Returned v) st [])
End

Definition yields_b_def:
 (yields_b ys1 ys2 (buriNative$Boolean _) = T) /\
 (yields_b ys1 ys2 (buriNative$Pair h (buriNative$Pair _ (buriNative$Pair _ (buriNative$Pair e buriNative$Nil)))) =
   (head_is "let" h /\ yields_b ys1 ys2 e)) /\
 (yields_b ys1 ys2 (buriNative$Pair h (buriNative$Pair _ (buriNative$Pair e buriNative$Nil))) =
   if head_is "do" h then yields_b ys1 ys2 e else member h ys2) /\
 (yields_b ys1 ys2 (buriNative$Pair h (buriNative$Pair _ buriNative$Nil)) = member h ys1) /\
 (yields_b ys1 ys2 _ = F)
End

Definition force_spec_def:
 force_spec ys1 ys2 v =
   if yields_b ys1 ys2 v then v else buriNative$L [buriNative$Symbol "_scm.assert-boolean";v]
End

Definition emit_if_spec_def:
 emit_if_spec (cexp:buriNative$value -> buriNative$value -> computation) ys1 ys2 t a b s =
   case t of
     buriNative$Boolean T => cexp a s
   | buriNative$Boolean F => cexp b s
   | _ => buriObserverEffects$bind (cexp (force_spec ys1 ys2 t) s) (\ct.
          buriObserverEffects$bind (cexp a s) (\ca.
          buriObserverEffects$bind (cexp b s) (\cb. buriObserverEffects$ret (buriNative$L [buriNative$Symbol "if";ct;ca;cb]))))
End

Definition clauses_spec_def:
 (clauses_spec (cexp:buriNative$value -> buriNative$value -> computation) ext ys1 ys2 buriNative$Nil s =
    buriObserverEffects$ret buriNative$Nil) /\
 (clauses_spec cexp ext ys1 ys2 (buriNative$Pair (buriNative$Pair t (buriNative$Pair b buriNative$Nil)) rest) s =
    buriObserverEffects$bind (cexp (force_spec ys1 ys2 t) s) (\ct.
    buriObserverEffects$bind (cexp b s) (\cb.
    buriObserverEffects$bind (clauses_spec cexp ext ys1 ys2 rest s) (\cr. buriObserverEffects$ret (buriNative$Pair (buriNative$L [ct;cb]) cr))))) /\
 (clauses_spec cexp ext ys1 ys2 _ s =
    ext "kl:shen.f-error" [buriNative$Symbol "_scm.emit-cond-clauses"])
End

val goals = [
("completed_after", ``!e res.
   buriEffectContract$completed (buriEffectBigStep$after e res) <=>
   buriEffectContract$completed res``),
 ("bind_after", ``!m k st v s1 e1. m st = Out (Returned v) s1 e1 ==>
   buriObserverEffects$bind m k st = buriEffectBigStep$after e1 (k v s1)``),
 ("bind_stop", ``!m k st. buriEffectBigStep$stops (m st) ==>
   buriObserverEffects$bind m k st = m st``),
 ("denotes_ext", ``!p op rho e m m'. same_comp m m' ==>
   denotes p op rho e m ==> denotes p op rho e m'``),
 ("denotes_app_ext", ``!p op f vs m m'. same_comp m m' ==>
   denotes_app p op f vs m ==> denotes_app p op f vs m'``),
 ("conv_seq", ``!A m B k st out.
   (!res. A res <=> buriEffectContract$completed res /\ m st = res) ==>
   (!v s1 res. B v s1 res <=> buriEffectContract$completed res /\ k v s1 = res) ==>
   (((?v s1 e1 o2. A (Out (Returned v) s1 e1) /\ B v s1 o2 /\
                   out = buriEffectBigStep$after e1 o2) \/
     (A out /\ buriEffectBigStep$stops out)) <=>
    buriEffectContract$completed out /\ buriObserverEffects$bind m k st = out)``),
 ("denotes_lit", ``!p op rho v.
   denotes p op rho (buriNative$Lit v) (buriObserverEffects$ret v)``),
 ("denotes_yields", ``!p op rho e v. buriEffectBigStep$yields p op rho e v ==>
   denotes p op rho e (buriObserverEffects$ret v)``),
("denotes_let", ``!p op rho s a b ma mb.
   denotes p op rho a ma ==>
   (!v. denotes p op (buriNative$bind rho s v) b (mb v)) ==>
   denotes p op rho (Let s a b) (buriObserverEffects$bind ma mb)``),
 ("denotes_if", ``!p op rho c a b mc mb.
   denotes p op rho c mc ==>
   (!v. denotes p op rho (case v of Boolean F => b | _ => a) (mb v)) ==>
   denotes p op rho (If c a b) (buriObserverEffects$bind mc mb)``),
 ("denotes_if_yields", ``!p op rho c a b cv m.
   yields p op rho c cv ==>
   denotes p op rho (case cv of Boolean F => b | _ => a) m ==>
   denotes p op rho (If c a b) m``),
 ("denotes_args", ``!p op rho es ms.
   LIST_REL (denotes p op rho) es ms ==>
   !K k. (!vs. buriEffectBigStep$monotone (λn. K n vs)) ==>
   (!vs st out. buriEffectBigStep$conv (λn. K n vs) st out <=>
      buriEffectContract$completed out /\ k vs st = out) ==>
   !st out. buriEffectBigStep$evs p op rho es K st out <=>
      buriEffectContract$completed out /\ seq_args ms k st = out``),
 ("denotes_call", ``!p op rho f es ms k.
   LIST_REL (denotes p op rho) es ms ==>
   (!vs. denotes_app p op f vs (k vs)) ==>
   denotes p op rho (Call f es) (seq_args ms k)``),
 ("denotes_call_pure", ``!p op rho f es vs m.
   LIST_REL (yields p op rho) es vs ==> denotes_app p op f vs m ==>
   denotes p op rho (Call f es) m``),
 ("yields_or_bool", ``!p op rho a b x y.
   yields p op rho a (Boolean x) ==> yields p op rho b (Boolean y) ==>
   yields p op rho (Or a b) (Boolean (x \/ y))``),
 ("yields_and_bool", ``!p op rho a b x y.
   yields p op rho a (Boolean x) ==> yields p op rho b (Boolean y) ==>
   yields p op rho (And a b) (Boolean (x /\ y))``),
("denotes_app_op", ``!p op f vs.
    p f = NONE ==> denotes_app p op f vs (op f vs)``),
 ("denotes_app_def", ``!p op f vs d m.
    p f = SOME d ==> LENGTH (buriNative$params d) = LENGTH vs ==>
    denotes p op (buriNative$arguments (buriNative$params d) vs) (buriNative$body d) m ==>
    denotes_app p op f vs m``),
 ("bind_ret_l", ``!v k.
    same_comp (buriObserverEffects$bind (buriObserverEffects$ret v) k) (k v)``),
 ("bind_ext", ``!m m' k k'. same_comp m m' ==>
    (!v. same_comp (k v) (k' v)) ==>
    same_comp (buriObserverEffects$bind m k) (buriObserverEffects$bind m' k')``),
 ("bind_ret_r", ``!m. same_comp (buriObserverEffects$bind m buriObserverEffects$ret) m``),
 ("bind_assoc", ``!m k h.
    same_comp (buriObserverEffects$bind (buriObserverEffects$bind m k) h)
              (buriObserverEffects$bind m (λv. buriObserverEffects$bind (k v) h))``),
 ("same_refl", ``!m. same_comp m m``),
 ("same_trans", ``!a b c. same_comp a b ==> same_comp b c ==> same_comp a c``),
("returns_def", ``!cexp ordc ext ys1 ys2 f vs d v.
   buriSchemeBranches$P f = SOME d ==>
   LENGTH (buriNative$params d) = LENGTH vs ==>
   buriEffectBigStep$yields buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     (buriNative$arguments (buriNative$params d) vs) (buriNative$body d) v ==>
   buriSchemeBranches$returns cexp ordc ext ys1 ys2 f vs v``),
 ("returns_prim", ``!cexp ordc ext ys1 ys2 f vs v.
   buriSchemeBranches$P f = NONE ==>
   (!st. buriSchemeBranches$op cexp ordc ext ys1 ys2 f vs st = Out (Returned v) st []) ==>
   buriSchemeBranches$returns cexp ordc ext ys1 ys2 f vs v``),
 ("yields_call_returns", ``!cexp ordc ext ys1 ys2 rho f es vs v.
   LIST_REL (buriEffectBigStep$yields buriSchemeBranches$P
              (buriSchemeBranches$op cexp ordc ext ys1 ys2) rho) es vs ==>
   buriSchemeBranches$returns cexp ordc ext ys1 ys2 f vs v ==>
   buriEffectBigStep$yields buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     rho (buriNative$Call f es) v``),
 ("denotes_app_returns", ``!cexp ordc ext ys1 ys2 f vs v.
   buriSchemeBranches$returns cexp ordc ext ys1 ys2 f vs v ==>
   denotes_app buriSchemeBranches$P (buriSchemeBranches$op cexp ordc ext ys1 ys2)
     f vs (buriObserverEffects$ret v)``),
 ("kleq_symbol", ``!x t. kleq x (Symbol t) = SOME (name_is t x)``),
 ("op_kleq", ``!cexp ordc ext ys1 ys2 a b r st.
   kleq a b = SOME r ==>
   buriSchemeBranches$op cexp ordc ext ys1 ys2 "kl:=" [a;b] st =
   Out (Returned (Boolean r)) st []``),
 ("op_eq_symbol", ``!cexp ordc ext ys1 ys2 s h st.
   buriSchemeBranches$op cexp ordc ext ys1 ys2 "eq?" [Symbol s;h] st =
   Out (Returned (Boolean (head_is s h))) st []``),
 ("kleq_fail", ``!v. kleq (L [Symbol "fail"]) v = SOME (is_fail v)``),
("kernel_element_returns", ``!cexp ordc ext ys1 ys2 x ys.
   returns cexp ordc ext ys1 ys2 "kl:buri.kernel.element?"
     [x; L (MAP Symbol ys)] (Boolean (member x ys))``),
 ("element_returns", ``!cexp ordc ext ys1 ys2 x ys.
   returns cexp ordc ext ys1 ys2 "kl:element?"
     [x; L (MAP Symbol ys)] (Boolean (member x ys))``),
 ("emit_let_exact", ``!cexp ordc ext ys1 ys2 x v b s.
   denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-let"
     [x;v;b;s] (emit_let_spec cexp x v b s)``),
 ("emit_equality_exact", ``!cexp ordc ext ys1 ys2 v1 v2 s u1 u2.
   pure_answer ext "kl:_scm.unbound-symbol?" [v1;s] (Boolean u1) ==>
   pure_answer ext "kl:_scm.unbound-symbol?" [v2;s] (Boolean u2) ==>
   denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-equality-check"
     [v1;v2;s] (emit_eq_spec cexp ordc ext u1 u2 v1 v2 s)``),
 ("yields_returns", ``!cexp ordc ext ys1 ys2 v.
   returns cexp ordc ext ys1 ys2 "kl:_scm.yields-boolean?" [v] (Boolean (yields_b ys1 ys2 v))``),
 ("force_returns", ``!cexp ordc ext ys1 ys2 v.
   returns cexp ordc ext ys1 ys2 "kl:_scm.force-boolean" [v] (force_spec ys1 ys2 v)``),
 ("emit_if_exact", ``!cexp ordc ext ys1 ys2 t a b s.
   denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-if"
     [t;a;b;s] (emit_if_spec cexp ys1 ys2 t a b s)``),
 ("emit_cond_clauses_exact", ``!cexp ordc ext ys1 ys2 cs s.
   denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond-clauses"
     [cs;s] (clauses_spec cexp ext ys1 ys2 cs s)``),
("emit_cond_exact", ``!cexp ordc ext ys1 ys2 cs s.
   denotes_app P (op cexp ordc ext ys1 ys2) "kl:_scm.emit-cond" [cs;s]
     (buriObserverEffects$bind (clauses_spec cexp ext ys1 ys2 cs s)
       (\r. buriObserverEffects$ret (Pair (Symbol "cond") r)))``),
 ("merge_call", ``!cexp ordc ext ys1 ys2 b1 f args.
   ("let*" = f) = F ==> ("let" = f) = F ==>
   returns cexp ordc ext ys1 ys2 "kl:_scm.merge-nested-lets"
     [L [Symbol "let"; L [b1]; Pair (Symbol f) args]]
     (buriOrderCallPass$merge_spec b1 (Pair (Symbol f) args))``),
 ("merge_star", ``!cexp ordc ext ys1 ys2 b1 bs b.
   returns cexp ordc ext ys1 ys2 "kl:_scm.merge-nested-lets"
     [L [Symbol "let"; L [b1]; L [Symbol "let*"; bs; b]]]
     (buriOrderCallPass$merge_spec b1 (L [Symbol "let*"; bs; b]))``),
 ("merge_let", ``!cexp ordc ext ys1 ys2 b1 b2 b.
   returns cexp ordc ext ys1 ys2 "kl:_scm.merge-nested-lets"
     [L [Symbol "let"; L [b1]; L [Symbol "let"; L [b2]; b]]]
     (buriOrderCallPass$merge_spec b1 (L [Symbol "let"; L [b2]; b]))``),
 ("merge_shaped", ``!cexp ordc ext ys1 ys2 f b1 obj.
   ("let*" = f) = F ==> ("let" = f) = F ==> buriOrderCallPass$shaped f obj ==>
   returns cexp ordc ext ys1 ys2 "kl:_scm.merge-nested-lets"
     [L [Symbol "let"; L [b1]; obj]] (buriOrderCallPass$merge_spec b1 obj)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL SchemeBranches.SchemeBranches." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SchemeBranches.SchemeBranches." goals;
val _ = export_theory();
