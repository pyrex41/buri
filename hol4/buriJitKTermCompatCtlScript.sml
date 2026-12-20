open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKTermTheory buriJitKTermBaseTheory buriJitKTermPrimTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitKTermCompatCtl";
val _ = numLib.prefer_num();

Definition MRel_def:
 MRel sealed j w m0 m <=>
  case (m0,m) of
    (MTau c0,MTau c) => buriJitKTerm$ObsT sealed j w c0 c
  | (MIO q0 k0,MIO q k) => q0 = q /\ (!r. buriJitKTerm$ObsT sealed j w (k0 r) (k r))
  | _ => F
End

Definition AppExn_def:
 AppExn sealed D k <=>
  !j w K0 K x f0 f s0 s. j <= k ==>
   buriJitKTerm$KRel sealed D j w K0 K ==> buriJitKTerm$VRel sealed D j w f0 f ==>
   buriJitKTerm$SRel sealed D j w s0 s ==>
   buriJitKTerm$ObsT sealed j w
     <|ctl := Ret f0; kont := KApply [VExn x]::K0; mem := s0|>
     <|ctl := Ret f; kont := KApply [VExn x]::K; mem := s|>
End

val goals = [
("srun_io", ``!sealed c q kk r.
 next_r (jit_rules_nr sealed) jit_profile c = MIO q kk ==>
 buriJitKTerm$srun sealed c [EvIO q r] (kk r)``),
("ObsT_of_MRel", ``!sealed j w c0 c. running_state c0 = T ==>
 (!x. buriJitKTerm$ObsT sealed j w
   <|ctl := Throw x; kont := c0.kont; mem := c0.mem|>
   <|ctl := Throw x; kont := c.kont; mem := c.mem|>) ==>
 MRel sealed j w (next_r (jit_rules_nr sealed) jit_profile c0)
                 (next_r (jit_rules_nr sealed) jit_profile c) ==>
 buriJitKTerm$ObsT sealed (SUC j) w c0 c``),
("ERel_sval", ``!sealed D k w rho0 e0 rho e v0 v.
 buriJitKTermBase$sval rho0 e0 = SOME v0 ==> buriJitKTermBase$sval rho e = SOME v ==>
 buriJitKTerm$VRel sealed D k w v0 v ==> buriJitKTerm$ERel sealed D k w rho0 e0 rho e``),
("ERel_throw_both", ``!sealed D k w rho0 e0 rho e x.
 (!ks0 s0. next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho0 e0; kont := ks0; mem := s0|> =
   MTau <|ctl := Throw x; kont := ks0; mem := s0|>) ==>
 (!ks s. next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho e; kont := ks; mem := s|> =
   MTau <|ctl := Throw x; kont := ks; mem := s|>) ==>
 buriJitKTerm$ERel sealed D k w rho0 e0 rho e``),
("lit_sval", ``!rho e v. buriJitLowerRel$lit_val e = SOME v ==> buriJitKTermBase$sval rho e = SOME v``),
("VRel_lit", ``!sealed D k w e v. buriJitLowerRel$lit_val e = SOME v ==> buriJitKTerm$VRel sealed D k w v v``),
("ERel_let", ``!sealed D k w x0 a0 b0 rho0 x a b rho.
 buriJitKTerm$ERel sealed D k w rho0 a0 rho a ==>
 (!j w' v0 v. j <= k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$VRel sealed D j w' v0 v ==>
   buriJitKTerm$ERel sealed D j w' ((x0,v0)::rho0) b0 ((x,v)::rho) b) ==>
 buriJitKTerm$ERel sealed D k w rho0 (ELet x0 a0 b0) rho (ELet x a b)``),
("ERel_if", ``!sealed D k w c0 a0 b0 rho0 c a b rho.
 buriJitKTerm$ERel sealed D k w rho0 c0 rho c ==>
 buriJitKTerm$ERel sealed D k w rho0 a0 rho a ==>
 buriJitKTerm$ERel sealed D k w rho0 b0 rho b ==>
 buriJitKTerm$ERel sealed D k w rho0 (EIf c0 a0 b0) rho (EIf c a b)``),
("ERel_and", ``!sealed D k w a0 b0 rho0 a b rho.
    ERel sealed D k w rho0 a0 rho a ==>
    ERel sealed D k w rho0 b0 rho b ==>
    ERel sealed D k w rho0 (EAnd a0 b0) rho (EAnd a b)``),
 ("ERel_or", ``!sealed D k w a0 b0 rho0 a b rho.
    ERel sealed D k w rho0 a0 rho a ==>
    ERel sealed D k w rho0 b0 rho b ==>
    ERel sealed D k w rho0 (EOr a0 b0) rho (EOr a b)``),
 ("ERel_type", ``!sealed D k w a0 rho0 a rho.
    ERel sealed D k w rho0 a0 rho a ==>
    ERel sealed D k w rho0 (EType a0) rho (EType a)``),
 ("ERel_cond", ``!sealed D cl0 cl k w rho0 rho.
    LIST_REL (\p0 p. ERel sealed D k w rho0 (FST p0) rho (FST p) /\
                     ERel sealed D k w rho0 (SND p0) rho (SND p)) cl0 cl ==>
    ERel sealed D k w rho0 (ECond cl0) rho (ECond cl)``),
 ("next_defun", ``!sealed rho f ps b ks s.
    next_r (jit_rules_nr sealed) jit_profile
      <|ctl := Eval rho (EDefun f ps b); kont := ks; mem := s|> =
    (if (jit_rules_nr sealed).defun_allowed s f then
       if nodupb ps then
         MTau <|ctl := Ret (VSym f); kont := ks;
                mem := <|heap := s.heap; gvals := s.gvals; gfuns := (f,FUser ps b)::s.gfuns|> |>
       else MTau <|ctl := Throw XBadDefinition; kont := ks; mem := s|>
     else MTau <|ctl := Throw XBadDefinition; kont := ks; mem := s|>)``),
 ("ERel_defun", ``!sealed D. D_wf sealed D ==> !k w rho0 rho f ps b.
    ERel sealed D k w rho0 (EDefun f ps b) rho (EDefun f ps b)``),
 ("KRel_KApply_exn", ``!sealed D k j w ks0 ks x.
    AppExn sealed D k ==> j <= k ==> KRel sealed D j w ks0 ks ==>
    KRel sealed D j w (KApply [VExn x]::ks0) (KApply [VExn x]::ks)``),
 ("ERel_trap", ``!sealed D k w a0 h0 rho0 a h rho.
    AppExn sealed D k ==> ERel sealed D k w rho0 a0 rho a ==>
    ERel sealed D k w rho0 h0 rho h ==>
    ERel sealed D k w rho0 (ETrap a0 h0) rho (ETrap a h)``),
("lookup_combine_notin", “!y ps (l:'a list). ~MEM y ps ==>
    buriKLValue$lookup y (ZIP (TAKE (MIN (LENGTH ps) (LENGTH l)) ps, TAKE (MIN (LENGTH ps) (LENGTH l)) l)) = NONE”),
 ("env_combine", “!sealed D j w ps args0 args.
    LIST_REL (VRel sealed D j w) args0 args ==> LENGTH ps = LENGTH args ==>
    EnvRel_with (VRel sealed D j) w ps
      (ZIP (TAKE (MIN (LENGTH ps) (LENGTH args0)) ps, TAKE (MIN (LENGTH ps) (LENGTH args0)) args0)) (ZIP (TAKE (MIN (LENGTH ps) (LENGTH args)) ps, TAKE (MIN (LENGTH ps) (LENGTH args)) args))”),
 ("env_cons", “!sealed D j w g x rho0 rho v0 v.
    EnvRel_with (VRel sealed D j) w g rho0 rho ==> VRel sealed D j w v0 v ==>
    EnvRel_with (VRel sealed D j) w (x::g) ((x,v0)::rho0) ((x,v)::rho)”),
 ("ObsT_fail", “!sealed D j w r K0 K s0 s.
    KRel sealed D j w K0 K ==> SRel sealed D j w s0 s ==>
    ObsT sealed j w <|ctl := Fail r; kont := K0; mem := s0|>
                    <|ctl := Fail r; kont := K; mem := s|>”),
 ("pout_obs", “!sealed D k j w o0 out K0 K s0 s.
    fund_below sealed D k ==> j < k ==> KRel sealed D j w K0 K ==>
    SRel sealed D j w s0 s ==> PoutRel sealed D j w o0 out ==>
    ObsT sealed j w (pout_config jit_profile o0 [] K0 s0)
                    (pout_config jit_profile out [] K s)”),
 ("Forall2_VBody_VRel", “!sealed D j w l0 l.
    LIST_REL (VBody sealed D (VRelF sealed D j) (SUC j) w) l0 l ==>
    LIST_REL (VRel sealed D (SUC j) w) l0 l”),
 ("arity_ok", “!sealed n m. arity_mismatch (jit_rules_nr sealed) n m = F ==> n = m”),
 ("AppExn_of", “!sealed D. prim_compat_statement sealed D ==>
    !k. fund_below sealed D k ==> AppExn sealed D k”),
("compat_lit", “!sealed D. buriJitKTerm$compat_lit_statement sealed D”),
 ("compat_var", “!sealed D. buriJitKTerm$compat_var_statement sealed D”),
 ("compat_let", “!sealed D. buriJitKTerm$compat_let_statement sealed D”),
 ("compat_if", “!sealed D. buriJitKTerm$compat_if_statement sealed D”),
 ("compat_and", “!sealed D. buriJitKTerm$compat_and_statement sealed D”),
 ("compat_or", “!sealed D. buriJitKTerm$compat_or_statement sealed D”),
 ("compat_cond", “!sealed D. buriJitKTerm$compat_cond_statement sealed D”),
 ("compat_type", “!sealed D. buriJitKTerm$compat_type_statement sealed D”),
("compat_defun", ``!sealed D. compat_defun_statement sealed D``),
 ("compat_trap_lt", ``!sealed D. prim_compat_statement sealed D ==>
   !k. fund_below sealed D k ==>
   !g a0 a h0 h. KRef sealed D g a0 a ==> KRef sealed D g h0 h ==>
   !w rho0 rho. wf_world w ==> EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   ERel sealed D k w rho0 (ETrap a0 h0) rho (ETrap a h)``),
 ("fund_below_down", ``!sealed D k j. j <= k ==>
   fund_below sealed D k ==> fund_below sealed D j``),
 ("compat_trap_of_fund", ``!sealed D. prim_compat_statement sealed D ==>
   fund_gen_statement sealed D ==> compat_trap_statement sealed D``),
 ("AppExn_fb", ``!sealed D k. fund_below sealed D k ==> AppExn sealed D k``),
 ("compat_trap_fb", ``!sealed D k. fund_below sealed D k ==>
   !g a0 a h0 h. KRef sealed D g a0 a ==> KRef sealed D g h0 h ==>
   !w rho0 rho. wf_world w ==> EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   ERel sealed D k w rho0 (ETrap a0 h0) rho (ETrap a h)``),
 ("compat_trap_of_gen", ``!sealed D. fund_gen_statement sealed D ==>
   compat_trap_statement sealed D``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "lookup_combine_notin" then 1 else 0)
 then print ("BURI_GOAL JitKTermCompatCtl.JitKTermCompatCtl." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKTermCompatCtl.JitKTermCompatCtl." goals;
val _ = export_theory();
