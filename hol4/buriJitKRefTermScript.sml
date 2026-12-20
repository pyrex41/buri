open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitLowerRelTheory buriJitLowerKontTheory buriJitKTermTheory;
val _ = new_theory "buriJitKRefTerm";
val _ = numLib.prefer_num();

Definition KTerm_def:
 KTerm sealed D g e0 e <=> buriJitKTerm$KRef sealed D g e e0
End

Definition om_x_def:
 om_x = of_string "x"
End
Definition om_body_def:
 om_body = EApp (EVar om_x) [EVar om_x]
End
Definition om_lam_def:
 om_lam = ELam om_x om_body
End
Definition omega_def:
 omega = EApp om_lam [om_lam]
End
Definition lamB_def:
 lamB v <=> ?r. v = VLam om_x om_body r
End

val (OmInv_rules,OmInv_ind,OmInv_cases) = Hol_reln `
 (!rho s. OmInv <|ctl := Eval rho omega; kont := []; mem := s|>) /\
 (!rho s. OmInv <|ctl := Eval rho om_lam; kont := [KHead [om_lam] rho]; mem := s|>) /\
 (!rho v s. lamB v ==>
    OmInv <|ctl := Ret v; kont := [KHead [om_lam] rho]; mem := s|>) /\
 (!rho v s. lamB v ==>
    OmInv <|ctl := Eval rho om_lam; kont := [KArgs v [] [] rho]; mem := s|>) /\
 (!rho u v s. lamB u /\ lamB v ==>
    OmInv <|ctl := Ret u; kont := [KArgs v [] [] rho]; mem := s|>) /\
 (!rho u s. lamB u /\ buriKLValue$lookup om_x rho = SOME u ==>
    OmInv <|ctl := Eval rho om_body; kont := []; mem := s|>) /\
 (!rho u s. lamB u /\ buriKLValue$lookup om_x rho = SOME u ==>
    OmInv <|ctl := Eval rho (EVar om_x); kont := [KHead [EVar om_x] rho]; mem := s|>) /\
 (!rho u v s. lamB u /\ lamB v /\ buriKLValue$lookup om_x rho = SOME u ==>
    OmInv <|ctl := Ret v; kont := [KHead [EVar om_x] rho]; mem := s|>) /\
 (!rho u v s. lamB u /\ lamB v /\ buriKLValue$lookup om_x rho = SOME u ==>
    OmInv <|ctl := Eval rho (EVar om_x); kont := [KArgs v [] [] rho]; mem := s|>)`;

Definition oom_text_def:
 oom_text = of_string "out of memory"
End

Definition e_oom_def:
 e_oom = ECall (of_string "simple-error") [EStr oom_text]
End

Definition st_oom_def:
 st_oom = <|heap := []; gvals := []; gfuns := [(of_string "simple-error", FPrim PSimpleError)]|>
End

Definition KTerm_compose_statement_def:
 KTerm_compose_statement sealed D <=>
 !g b0 b1 e rho s.
 buriJitKTerm$D_wf sealed D ==> KTerm sealed D g b0 b1 ==> KTerm sealed D g b1 e ==> EVERY (\p. buriJitKTerm$fo (SND p)) rho ==>
 (!x. MEM x g ==> ?v. buriKLValue$lookup x rho = SOME v) ==>
 buriJitKTerm$StoreHas D s ==> store_ok s ==>
 (!v s'. buriJitKTerm$srun sealed <|ctl := Eval rho b0; kont := []; mem := s|> []
                     <|ctl := Ret v; kont := []; mem := s'|> ==> buriJitKTerm$fo v ==>
   ?s0 w. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := []; mem := s|> []
                      <|ctl := Ret v; kont := []; mem := s0|> /\
          buriJitKTerm$wext (buriJitKTerm$id_world s) w /\ buriJitKTerm$GStore w s0 s') /\
 (!x s'. buriJitKTerm$srun sealed <|ctl := Eval rho b0; kont := []; mem := s|> []
                     <|ctl := Throw x; kont := []; mem := s'|> ==>
   ?s0 w. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := []; mem := s|> []
                      <|ctl := Throw x; kont := []; mem := s0|> /\
          buriJitKTerm$wext (buriJitKTerm$id_world s) w /\ buriJitKTerm$GStore w s0 s')
End

Definition KTerm_checker_statement_def:
 KTerm_checker_statement sealed D chk <=>
 !g e0 e. buriJitKTerm$D_wf sealed D ==> chk g e0 e ==> KTerm sealed D g e0 e
End

val goals = [
("eq_depth_r_same_id", ``!R1 R2 P h d a b.
    R1.object_identity = R2.object_identity ==>
    eq_depth_r R1 P h d a b = eq_depth_r R2 P h d a b``),
 ("eq_depth_r_nr", ``!sealed P h d a b.
    eq_depth_r (buriJitKTerm$jit_rules_nr sealed) P h d a b =
    eq_depth_r (jit_rules sealed) P h d a b``),
 ("prim_rule_r_nr", ``!sealed P p args s.
    prim_rule_r (buriJitKTerm$jit_rules_nr sealed) P p args s =
    prim_rule_r (jit_rules sealed) P p args s``),
 ("call_named_r_nr", ``!sealed P g args k s.
    call_named_r (buriJitKTerm$jit_rules_nr sealed) P g args k s =
    call_named_r (jit_rules sealed) P g args k s``),
("apply_value_r_nr", “!sealed P f args k s.
    apply_value_r (jit_rules_nr sealed) P f args k s =
    apply_value_r (jit_rules sealed) P f args k s”),
 ("next_r_nr", “!sealed P c. (!r. c.ctl <> Fail r) ==>
    next_r (jit_rules_nr sealed) P c = next_r (jit_rules sealed) P c”),
 ("step_nr_sub", “!sealed P c l c'.
    step_r (jit_rules_nr sealed) P c l c' ==> step_r (jit_rules sealed) P c l c'”),
 ("srun_nr_sub", “!sealed c t c'.
    buriJitKTerm$srun sealed c t c' ==>
    star (step_r (jit_rules sealed) jit_profile) c t c'”),
("lamB_tagged", ``!rho s. lamB (VLam om_x om_body (tagged_env rho s))``),
 ("om_var_next", ``!sealed rho u k s. buriKLValue$lookup om_x rho = SOME u ==>
   next_r (buriJitKTerm$jit_rules_nr sealed) jit_profile
     <|ctl := Eval rho (EVar om_x); kont := k; mem := s|> =
   MTau <|ctl := Ret u; kont := k; mem := s|>``),
 ("om_step", ``!sealed c. OmInv c ==> ?c'.
   next_r (buriJitKTerm$jit_rules_nr sealed) jit_profile c = MTau c' /\ OmInv c'``),
 ("om_srun", ``!sealed c t c'. buriJitKTerm$srun sealed c t c' ==>
   OmInv c ==> OmInv c'``),
("runs_tau",
  “!sealed n c c1 t c'.
     next_r (jit_rules_nr sealed) jit_profile c = MTau c1 ==>
     buriJitKTerm$runs sealed n c1 t c' ==>
     buriJitKTerm$runs sealed (SUC n) c t c'”),
 ("e_oom_runs",
  “!sealed. buriJitKTerm$runs sealed 3
    <|ctl := Eval [] e_oom; kont := []; mem := st_oom|> []
    <|ctl := Throw (XUser oom_text); kont := []; mem := st_oom|>”),
 ("KTerm_omega_refuted",
  “!sealed. ~KTerm sealed [] [] e_oom omega”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitKRefTerm.JitKRefTerm." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKRefTerm.JitKRefTerm." goals;
val _ = export_theory();
