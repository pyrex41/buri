open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKTermTheory buriJitKTermBaseTheory;
val _ = new_theory "buriJitKTermCompatClo";
val _ = numLib.prefer_num();

Definition kapp_def:
 kapp rest ks = (case rest of [] => ks | _ => KApply rest::ks)
End

Definition LamBody_def:
 LamBody sealed D k w x0 rho0 b0 x rho b <=>
  !j w' l0 l a0 a. j < k ==> buriJitKTerm$wext w w' ==> MEM (l0,l) w' ==>
    buriJitKTerm$VRel sealed D j w' a0 a ==>
    buriJitKTerm$ERel sealed D j w'
      ((x0,a0)::(id_key,VVec l0)::rho0) b0 ((x,a)::(id_key,VVec l)::rho) b
End

Definition FrzBody_def:
 FrzBody sealed D k w rho0 b0 rho b <=>
  !j w' l0 l. j < k ==> buriJitKTerm$wext w w' ==> MEM (l0,l) w' ==>
    buriJitKTerm$ERel sealed D j w' ((id_key,VVec l0)::rho0) b0 ((id_key,VVec l)::rho) b
End

Definition FvOk_def:
 FvOk g (rho0:(num list # value) list) (rho:(num list # value) list) e <=>
  !y. MEM y (fv e) ==> MEM y g \/
    (buriKLValue$lookup y rho0 = NONE /\ buriKLValue$lookup y rho = NONE)
End

Definition MoveRel_def:
 MoveRel sealed j w m0 m <=>
  case (m0,m) of
    (MTau c0,MTau c) => buriJitKTerm$ObsT sealed j w c0 c
  | (MIO q0 kk0,MIO q kk) => q0 = q /\ (!r. buriJitKTerm$ObsT sealed j w (kk0 r) (kk r))
  | _ => F
End

Definition AppAt_def:
 AppAt sealed D j <=>
  !w ks0 ks f0 f args0 args s0 s.
    buriJitKTerm$KRel sealed D j w ks0 ks ==>
    buriJitKTerm$VRel sealed D j w f0 f ==>
    LIST_REL (buriJitKTerm$VRel sealed D j w) args0 args ==>
    buriJitKTerm$SRel sealed D j w s0 s ==>
    buriJitKTerm$ObsT sealed j w
      <|ctl := Ret f0; kont := KApply args0::ks0; mem := s0|>
      <|ctl := Ret f; kont := KApply args::ks; mem := s|>
End

val goals = [
("continue_jit", ``!rest ks c s.
    buriKLControl$continue_with jit_profile rest ks c s =
    <|ctl := c; kont := kapp rest ks; mem := s|>``),
 ("Forall2_firstn", ``!(Q:'a -> 'b -> bool) n l0 l.
    LIST_REL Q l0 l ==> LIST_REL Q (TAKE n l0) (TAKE n l)``),
 ("Forall2_skipn", ``!(Q:'a -> 'b -> bool) n l0 l.
    LIST_REL Q l0 l ==> LIST_REL Q (DROP n l0) (DROP n l)``),
 ("len_firstn", ``!n (l:'a list). LENGTH (TAKE n l) = MIN n (LENGTH l)``),
 ("lookup_combine_rel", ``!(Q:value -> value -> bool) ps l0 l.
    LIST_REL Q l0 l ==> LENGTH ps <= LENGTH l0 ==> !y. MEM y ps ==>
    ?v0 v. buriKLValue$lookup y (ZIP (TAKE (MIN (LENGTH ps) (LENGTH l0)) ps, TAKE (MIN (LENGTH ps) (LENGTH l0)) l0)) = SOME v0 /\
           buriKLValue$lookup y (ZIP (TAKE (MIN (LENGTH ps) (LENGTH l)) ps, TAKE (MIN (LENGTH ps) (LENGTH l)) l)) = SOME v /\ Q v0 v``),
 ("lookup_combine_notin", ``!ps (l:value list) y. ~MEM y ps ==>
    buriKLValue$lookup y (ZIP (TAKE (MIN (LENGTH ps) (LENGTH l)) ps, TAKE (MIN (LENGTH ps) (LENGTH l)) l)) = NONE``),
 ("fund_below_down", ``!sealed D k j. j <= k ==>
    buriJitKTerm$fund_below sealed D k ==> buriJitKTerm$fund_below sealed D j``),
 ("VRel_vec", ``!sealed D k w l0 l. MEM (l0,l) w ==>
    buriJitKTerm$VRel sealed D k w (VVec l0) (VVec l)``),
("closure_id_tagged", “!rho s. closure_id (tagged_env rho s) = SOME (LENGTH s.heap)”),
 ("SRel_alloc", “!sealed D k w s0 s. SRel sealed D k w s0 s ==>
   let w' = (LENGTH s0.heap,LENGTH s.heap)::w in
     wext w w' /\ SRel sealed D k w' (with_cell s0) (with_cell s)”),
 ("next_lam", “!sealed rho x b ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho (ELam x b); kont := ks; mem := s|> =
   MTau <|ctl := Ret (VLam x b (tagged_env rho s)); kont := ks; mem := with_cell s|>”),
 ("next_frz", “!sealed rho b ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho (EFreeze b); kont := ks; mem := s|> =
   MTau <|ctl := Ret (VFrozen b (tagged_env rho s)); kont := ks; mem := with_cell s|>”),
 ("ERel_norm", “!sealed D j i w r0 e0 r e.
   i <= j ==> ERel sealed D i w r0 e0 r e ==>
   ERel_with sealed D (VRelF sealed D j) i w r0 e0 r e”),
 ("VRel_lam_tagged", “!sealed D j w x0 b0 rho0 s0 x b rho s.
   MEM (LENGTH s0.heap,LENGTH s.heap) w ==>
   (!i w' a0 a. i < j ==> wext w w' ==> VRel sealed D i w' a0 a ==>
     ERel sealed D i w' ((x0,a0)::tagged_env rho0 s0) b0 ((x,a)::tagged_env rho s) b) ==>
   VRel sealed D j w (VLam x0 b0 (tagged_env rho0 s0)) (VLam x b (tagged_env rho s))”),
 ("VRel_frz_tagged", “!sealed D j w b0 rho0 s0 b rho s.
   MEM (LENGTH s0.heap,LENGTH s.heap) w ==>
   (!i w'. i < j ==> wext w w' ==> ERel sealed D i w' (tagged_env rho0 s0) b0 (tagged_env rho s) b) ==>
   VRel sealed D j w (VFrozen b0 (tagged_env rho0 s0)) (VFrozen b (tagged_env rho s))”),
 ("alloc_step", “!sealed D k w rho0 e0 rho e ks0 ks s0 s mk0 mk.
   (!ks0' s0'. next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho0 e0; kont := ks0'; mem := s0'|> =
     MTau <|ctl := Ret (mk0 (tagged_env rho0 s0')); kont := ks0'; mem := with_cell s0'|>) ==>
   (!ks' s'. next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho e; kont := ks'; mem := s'|> =
     MTau <|ctl := Ret (mk (tagged_env rho s')); kont := ks'; mem := with_cell s'|>) ==>
   KRel sealed D (SUC k) w ks0 ks ==> SRel sealed D (SUC k) w s0 s ==>
   (!w'. wext w w' ==> MEM (LENGTH s0.heap,LENGTH s.heap) w' ==>
     VRel sealed D k w' (mk0 (tagged_env rho0 s0)) (mk (tagged_env rho s))) ==>
   ObsT sealed (SUC k) w <|ctl := Eval rho0 e0; kont := ks0; mem := s0|>
     <|ctl := Eval rho e; kont := ks; mem := s|>”),
("lam_core", “!sealed D k w x0 rho0 b0 x rho b.
    LamBody sealed D k w x0 rho0 b0 x rho b ==>
    ERel sealed D k w rho0 (ELam x0 b0) rho (ELam x b)”),
 ("frz_core", “!sealed D k w rho0 b0 rho b.
    FrzBody sealed D k w rho0 b0 rho b ==>
    ERel sealed D k w rho0 (EFreeze b0) rho (EFreeze b)”),
 ("EnvRel_tagged", “!sealed D j w g rho0 rho l0 l.
    EnvRel_with (VRel sealed D j) w g rho0 rho ==> MEM (l0,l) w ==>
    EnvRel_with (VRel sealed D j) w (id_key::g)
      ((id_key,VVec l0)::rho0) ((id_key,VVec l)::rho)”),
 ("EnvRel_arg", “!sealed D j w g rho0 rho x a0 a.
    EnvRel_with (VRel sealed D j) w g rho0 rho ==> VRel sealed D j w a0 a ==>
    EnvRel_with (VRel sealed D j) w (x::g) ((x,a0)::rho0) ((x,a)::rho)”),
 ("compat_lambda", “!sealed D. compat_lambda_statement sealed D”),
 ("compat_freeze", “!sealed D. compat_freeze_statement sealed D”),
 ("FvOk_tagged", “!g rho0 rho l0 l e. FvOk g rho0 rho e ==>
    FvOk (id_key::g) ((id_key,VVec l0)::rho0) ((id_key,VVec l)::rho) e”),
 ("FvOk_lam", “!g rho0 rho x (a0:value) (a:value) b. FvOk g rho0 rho (ELam x b) ==>
    FvOk (x::g) ((x,a0)::rho0) ((x,a)::rho) b”),
("compat_lambda_lt", “!sealed D k w g rho0 rho x b.
   fund_below sealed D k ==> wf_world w ==>
   EnvRel_with (buriJitKTerm$VRel sealed D k) w g rho0 rho ==>
   FvOk g rho0 rho (ELam x b) ==>
   buriJitKTerm$ERel sealed D k w rho0 (ELam x b) rho (ELam x b)”),
 ("compat_freeze_lt", “!sealed D k w g rho0 rho b.
   fund_below sealed D k ==> wf_world w ==>
   EnvRel_with (buriJitKTerm$VRel sealed D k) w g rho0 rho ==>
   FvOk g rho0 rho (EFreeze b) ==>
   buriJitKTerm$ERel sealed D k w rho0 (EFreeze b) rho (EFreeze b)”),
 ("next_KApply", “!sealed f args ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret f; kont := KApply args::ks; mem := s|> =
   apply_value_r (jit_rules_nr sealed) jit_profile f args ks s”),
 ("app_step", “!sealed D j w f0 f args0 args ks0 ks s0 s.
   buriJitKTerm$KRel sealed D j w ks0 ks ==> buriJitKTerm$SRel sealed D j w s0 s ==>
   MoveRel sealed j w (apply_value_r (jit_rules_nr sealed) jit_profile f0 args0 ks0 s0)
                      (apply_value_r (jit_rules_nr sealed) jit_profile f args ks s) ==>
   buriJitKTerm$ObsT sealed (SUC j) w
     <|ctl := Ret f0; kont := KApply args0::ks0; mem := s0|>
     <|ctl := Ret f; kont := KApply args::ks; mem := s|>”),
 ("throw_rel", “!sealed D j w x ks0 ks s0 s.
   buriJitKTerm$KRel sealed D j w ks0 ks ==> buriJitKTerm$SRel sealed D j w s0 s ==>
   MoveRel sealed j w (MTau <|ctl := Throw x; kont := ks0; mem := s0|>)
                      (MTau <|ctl := Throw x; kont := ks; mem := s|>)”),
 ("fail_obs", “!sealed D j w r ks0 ks s0 s.
   buriJitKTerm$KRel sealed D j w ks0 ks ==> buriJitKTerm$SRel sealed D j w s0 s ==>
   buriJitKTerm$ObsT sealed j w <|ctl := Fail r; kont := ks0; mem := s0|>
                              <|ctl := Fail r; kont := ks; mem := s|>”),
 ("wrong_obs", “!sealed j w why0 why ks0 ks s0 s.
   buriJitKTerm$ObsT sealed j w <|ctl := Wrong why0; kont := ks0; mem := s0|>
                              <|ctl := Wrong why; kont := ks; mem := s|>”),
 ("KRel_kapp", “!sealed D j w ks0 ks rest0 rest.
   buriJitKTerm$KRel sealed D j w ks0 ks ==> AppAll sealed D j w ks0 ks ==>
   LIST_REL (buriJitKTerm$VRel sealed D j w) rest0 rest ==>
   buriJitKTerm$KRel sealed D j w (kapp rest0 ks0) (kapp rest ks)”),
("pout_obs", “!sealed D j w out0 out rest0 rest ks0 ks s0 s.
    fund_below sealed D (SUC j) ==>
    buriJitKTerm$KRel sealed D j w ks0 ks ==> AppAll sealed D j w ks0 ks ==>
    LIST_REL (VRel sealed D j w) rest0 rest ==> SRel sealed D j w s0 s ==>
    PoutRel sealed D j w out0 out ==>
    ObsT sealed j w (pout_config jit_profile out0 rest0 ks0 s0) (pout_config jit_profile out rest ks s)”),
 ("VRel_partial_j", “!sealed D j w g vs0 vs.
    LIST_REL (VRel sealed D j w) vs0 vs ==>
    VRel sealed D j w (VPartial g vs0) (VPartial g vs)”),
 ("call_rel", “!sealed D j w g vs0 vs ks0 ks s0 s.
    fund_below sealed D (SUC j) ==> prim_compat_statement sealed D ==>
    buriJitKTerm$KRel sealed D j w ks0 ks ==> AppAll sealed D j w ks0 ks ==>
    LIST_REL (VRel sealed D j w) vs0 vs ==> SRel sealed D j w s0 s ==>
    MoveRel sealed j w (call_named_r (jit_rules_nr sealed) jit_profile g vs0 ks0 s0)
                       (call_named_r (jit_rules_nr sealed) jit_profile g vs ks s)”),
 ("AppAll_of_AppAt", “!sealed D n w ks0 ks.
    (!i. i <= n ==> AppAt sealed D i) ==> buriJitKTerm$KRel sealed D n w ks0 ks ==>
    AppAll sealed D n w ks0 ks”),
 ("Forall2_VRel_unfold", “!sealed D j w l0 l.
    LIST_REL (VBody sealed D (VRelF sealed D j) (SUC j) w) l0 l ==>
    LIST_REL (VRel sealed D (SUC j) w) l0 l”),
 ("app_at_step", “!sealed D k n.
    fund_below sealed D k ==> prim_compat_statement sealed D ==> SUC n <= k ==>
    (!i. i <= n ==> AppAt sealed D i) ==> AppAt sealed D (SUC n)”),
 ("app_at", “!sealed D k. fund_below sealed D k ==> prim_compat_statement sealed D ==>
    !j. j <= k ==> AppAt sealed D j”),
 ("app_rel", “!sealed D k w ks0 ks.
    fund_below sealed D k ==> prim_compat_statement sealed D ==>
    buriJitKTerm$KRel sealed D k w ks0 ks ==> AppAll sealed D k w ks0 ks”),
("compat_app_core", ``!sealed D k w rho0 h0 as0 rho h as1.
   fund_below sealed D k ==> prim_compat_statement sealed D ==>
   (!j w'. j < k ==> wext w w' ==> ERel sealed D j w' rho0 h0 rho h) ==>
   LIST_REL (\a0 a. !j w'. j < k ==> wext w w' ==>
     ERel sealed D j w' rho0 a0 rho a) as0 as1 ==>
   ERel sealed D k w rho0 (EApp h0 as0) rho (EApp h as1)``),
 ("fv_app_head", ``!h args y. MEM y (fv h) ==> MEM y (fv (EApp h args))``),
 ("fv_app_arg", ``!h a rest y. MEM y (fv a) ==> MEM y (fv (EApp h (a::rest)))``),
 ("fv_app_rest", ``!h a rest y.
   MEM y (fv (EApp h rest)) ==> MEM y (fv (EApp h (a::rest)))``),
 ("FvOk_args", ``!g (rho0:(num list # value) list) (rho:(num list # value) list) h args.
   FvOk g rho0 rho (EApp h args) ==> EVERY (FvOk g rho0 rho) args``),
 ("compat_app_lt", ``!sealed D k w g rho0 rho h args.
   fund_below sealed D k ==> prim_compat_statement sealed D ==> wf_world w ==>
   EnvRel_with (VRel sealed D k) w g rho0 rho ==> FvOk g rho0 rho (EApp h args) ==>
   ERel sealed D k w rho0 (EApp h args) rho (EApp h args)``),
 ("compat_app_of_fund", ``!sealed D.
   fund_gen_statement sealed D ==> prim_compat_statement sealed D ==>
   compat_app_statement sealed D``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "Forall2_firstn" orelse id = "Forall2_skipn" then 2 else if id = "len_firstn" then 1 else 0)
 then print ("BURI_GOAL JitKTermCompatClo.JitKTermCompatClo." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKTermCompatClo.JitKTermCompatClo." goals;
val _ = export_theory();
