open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKTermTheory;
val _ = new_theory "buriJitKTermBase";
val _ = numLib.prefer_num();

Definition vptrs_def:
 (vptrs (VCons a b) = vptrs a ++ vptrs b) /\
 (vptrs (VVec l) = [l]) /\
 (vptrs _ = [])
End

Definition nontrap_def:
 nontrap f = (case f of KTrap _ _ => F | _ => T)
End

Definition sval_def:
 sval rho e = (case e of EVar x => buriKLValue$lookup x rho
                       | _ => buriJitLowerRel$lit_val e)
End

Definition ObsTr_def:
 ObsTr sealed k w t1 c0 c <=>
  !n t c'. n < k ==> buriJitKTerm$runs sealed n c t c' ==>
   (!v s. c' = <|ctl := Ret v; kont := []; mem := s|> ==> ?v0 s0 w'.
     buriJitKTerm$srun sealed c0 (t1 ++ t) <|ctl := Ret v0; kont := []; mem := s0|> /\
     buriJitKTerm$wext w w' /\ buriJitKTerm$GVal w' v0 v /\ buriJitKTerm$GStore w' s0 s) /\
   (!x s. c' = <|ctl := Throw x; kont := []; mem := s|> ==> ?s0 w'.
     buriJitKTerm$srun sealed c0 (t1 ++ t) <|ctl := Throw x; kont := []; mem := s0|> /\
     buriJitKTerm$wext w w' /\ buriJitKTerm$GStore w' s0 s) /\
   (!why. next_r (jit_rules_nr sealed) jit_profile c' = MWrong why ==> ?c0' why0.
     buriJitKTerm$srun sealed c0 (t1 ++ t) c0' /\ next_r (jit_rules_nr sealed) jit_profile c0' = MWrong why0)
End

Definition nonterm_def:
 nonterm sealed c = (case next_r (jit_rules_nr sealed) jit_profile c of
                       MTau _ => T | MIO _ _ => T | _ => F)
End

Definition asbool_def:
 asbool v = (case v of VBool b => SOME b | _ => NONE)
End
Definition swap_ok_def:
 swap_ok sealed c d <=>
   next_r (jit_rules_nr sealed) jit_profile c = next_r (jit_rules_nr sealed) jit_profile d /\
   running_state c /\ running_state d /\ c.mem = d.mem /\
   ?f f' ks. c.kont = f::ks /\ d.kont = f'::ks /\ nontrap f /\ nontrap f'
End

Definition AppRel_def:
 AppRel sealed D k w f0 f ks0 ks <=>
   !j w' args0 args s0 s. j <= k ==> buriJitKTerm$wext w w' ==>
     LIST_REL (buriJitKTerm$VRel sealed D j w') args0 args ==>
     buriJitKTerm$SRel sealed D j w' s0 s ==>
     buriJitKTerm$ObsT sealed j w'
       <|ctl := Ret f0; kont := KApply args0::ks0; mem := s0|>
       <|ctl := Ret f; kont := KApply args::ks; mem := s|>
End

Definition AppAll_def:
 AppAll sealed D k w ks0 ks <=>
   !j w' f0 f. j <= k ==> buriJitKTerm$wext w w' ==>
     buriJitKTerm$VRel sealed D j w' f0 f ==> AppRel sealed D j w' f0 f ks0 ks
End

Definition closed_set_def:
 closed_set h locs <=>
   !p xs. MEM p locs ==> p < LENGTH h /\ EL p h = xs ==>
     !l. MEM l (FLAT (MAP vptrs xs)) ==> MEM l locs
End

Definition dptr_def:
 (dptr A (buriKLValue$VCons a b) <=> dptr A a /\ dptr A b) /\
 (dptr A (buriKLValue$VVec l) <=> A l) /\
 (dptr A _ <=> T)
End

Definition closed_alloc_def:
 closed_alloc h locs <=>
   !p. MEM p locs ==> ?xs. p < LENGTH h /\ EL p h = xs /\
     EVERY (dptr (\l. MEM l locs)) xs
End

Definition pgf_def:
 pgf s out = case out of ORet _ s' => (s'.gfuns = s.gfuns) | _ => T
End

Definition move_gf_def:
 move_gf s mv = case mv of
   MTau c => (c.mem.gfuns = s.gfuns)
 | MIO _ kk => (!r. (kk r).mem.gfuns = s.gfuns)
 | _ => T
End

Definition gfd_def:
 gfd sealed s s' <=>
   s'.gfuns = s.gfuns \/
   ?f d. (jit_rules_nr sealed).defun_allowed s f /\ s'.gfuns = (f,d)::s.gfuns
End

Definition move_gfd_def:
 move_gfd sealed s mv = case mv of
   MTau c => gfd sealed s c.mem
 | MIO _ kk => (!r. gfd sealed s (kk r).mem)
 | _ => T
End

val goals = [
("wext_trans", “!w1 w2 w3. wext w1 w2 ==> wext w2 w3 ==> wext w1 w3”),
 ("same_id_incl", “!w w' r0 r. (!p. MEM p w ==> MEM p w') ==>
    buriJitKTerm$same_id w r0 r ==> buriJitKTerm$same_id w' r0 r”),
 ("VBody_mono", “!sealed D vr vr' k j w v0 v. j <= k ==>
    (!i. i < j ==> vr i = vr' i) ==>
    VBody sealed D vr k w v0 v ==> VBody sealed D vr' j w v0 v”),
 ("VBody_wext", “!sealed D vr k w w' v0 v. wext w w' ==>
    VBody sealed D vr k w v0 v ==> VBody sealed D vr k w' v0 v”),
 ("VRel_down", “!sealed D. VRel_down_statement sealed D”),
 ("VRel_wext", “!sealed D. VRel_wext_statement sealed D”),
 ("VRelF_agree", “!sealed D k j i. j <= k ==> i <= j ==>
    VRelF sealed D k i = VRelF sealed D j i”),
 ("KRel_with_norm", “!sealed D k j w ks0 ks. j <= k ==>
    (KRel_with sealed D (VRelF sealed D k) j w ks0 ks <=> KRel sealed D j w ks0 ks)”),
 ("KRel_iff", “!sealed D k w ks0 ks. KRel sealed D k w ks0 ks <=>
    !j. j <= k ==> !w'. wext w w' ==>
    (!v0 v s0 s. VRel sealed D j w' v0 v ==> SRel sealed D j w' s0 s ==>
      ObsT sealed j w' <|ctl := Ret v0; kont := ks0; mem := s0|>
                       <|ctl := Ret v; kont := ks; mem := s|>) /\
    (!x s0 s. SRel sealed D j w' s0 s ==>
      ObsT sealed j w' <|ctl := Throw x; kont := ks0; mem := s0|>
                       <|ctl := Throw x; kont := ks; mem := s|>)”),
 ("ERel_iff", “!sealed D k w r0 e0 r e. ERel sealed D k w r0 e0 r e <=>
    !j. j <= k ==> !w'. wext w w' ==> !ks0 ks. KRel sealed D j w' ks0 ks ==>
    !s0 s. SRel sealed D j w' s0 s ==>
      ObsT sealed j w' <|ctl := Eval r0 e0; kont := ks0; mem := s0|>
                       <|ctl := Eval r e; kont := ks; mem := s|>”),
 ("ERel_down", “!sealed D. ERel_down_statement sealed D”),
 ("ERel_wext", “!sealed D k w w' r0 e0 r e. wext w w' ==>
    ERel sealed D k w r0 e0 r e ==> ERel sealed D k w' r0 e0 r e”),
("KRel_down", “!sealed D k j w k0 k1. j <= k ==>
    KRel sealed D k w k0 k1 ==> KRel sealed D j w k0 k1”),
 ("KRel_wext", “!sealed D k w w' k0 k1. wext w w' ==>
    KRel sealed D k w k0 k1 ==> KRel sealed D k w' k0 k1”),
 ("KRel_mono", “!sealed D k j w w' k0 k1. j <= k ==> wext w w' ==>
    KRel sealed D k w k0 k1 ==> KRel sealed D j w' k0 k1”),
 ("ERel_mono", “!sealed D k j w w' r0 e0 r e. j <= k ==> wext w w' ==>
    ERel sealed D k w r0 e0 r e ==> ERel sealed D j w' r0 e0 r e”),
 ("VRel_mono", “!sealed D k j w w' v0 v. j <= k ==> wext w w' ==>
    VRel sealed D k w v0 v ==> VRel sealed D j w' v0 v”),
 ("Forall2_VRel_mono", “!sealed D k j w w' l0 l. j <= k ==> wext w w' ==>
    LIST_REL (VRel sealed D k w) l0 l ==> LIST_REL (VRel sealed D j w') l0 l”),
 ("SRel_wf", “!sealed D k w s0 s. SRel sealed D k w s0 s ==> wf_world w”),
 ("SRel_down", “!sealed D k j w s0 s. j <= k ==>
    SRel sealed D k w s0 s ==> SRel sealed D j w s0 s”),
 ("SRel_wext_cells", “!sealed D k w w' s0 s.
    SRel sealed D k w s0 s ==> wext w w' ==>
    (!l0 l. MEM (l0,l) w' ==> MEM (l0,l) w \/
      (?c0 c. l0 < LENGTH s0.heap /\ EL l0 s0.heap = c0 /\
              l < LENGTH s.heap /\ EL l s.heap = c /\
              LIST_REL (VRel sealed D k w') c0 c)) ==>
    SRel sealed D k w' s0 s”),
 ("EnvRel_mono", “!sealed D k j w w' g r0 r. j <= k ==> wext w w' ==>
    EnvRel_with (VRel sealed D k) w g r0 r ==>
    EnvRel_with (VRel sealed D j) w' g r0 r”),
 ("KRef_scope", “!sealed D. KRef_scope_statement sealed D”),
 ("ObsT_down", “!sealed k j w c0 c. j <= k ==>
    ObsT sealed k w c0 c ==> ObsT sealed j w c0 c”),
("ObsT_wext_anti", “!sealed k w w' c0 c.
    buriJitKTerm$wext w w' ==> buriJitKTerm$ObsT sealed k w' c0 c ==>
    buriJitKTerm$ObsT sealed k w c0 c”),
 ("ObsT_0", “!sealed w c0 c. buriJitKTerm$ObsT sealed 0 w c0 c”),
 ("ObsT_ObsTr", “!sealed k w c0 c.
    buriJitKTerm$ObsT sealed k w c0 c <=> ObsTr sealed k w [] c0 c”),
 ("srun_trans", “!sealed c1 t1 c2 t2 c3.
    buriJitKTerm$srun sealed c1 t1 c2 ==> buriJitKTerm$srun sealed c2 t2 c3 ==>
    buriJitKTerm$srun sealed c1 (t1 ++ t2) c3”),
 ("srun_tau", “!sealed c c' t c''.
    next_r (jit_rules_nr sealed) jit_profile c = MTau c' ==>
    buriJitKTerm$srun sealed c' t c'' ==> buriJitKTerm$srun sealed c t c''”),
 ("srun_res", “!sealed c x r t c''.
    running_state c = T ==> (jit_rules_nr sealed).resource_exn r = SOME x ==>
    buriJitKTerm$srun sealed <|ctl := Throw x; kont := c.kont; mem := c.mem|> t c'' ==>
    buriJitKTerm$srun sealed c t c''”),
 ("srun_refl", “!sealed c. buriJitKTerm$srun sealed c [] c”),
 ("ObsTr_anti", “!sealed k w t1 t2 c0 c0' c.
    buriJitKTerm$srun sealed c0 t1 c0' ==> ObsTr sealed k w t2 c0' c ==>
    ObsTr sealed k w (t1 ++ t2) c0 c”),
 ("ObsT_anti", “!sealed k w c0 c0' c.
    buriJitKTerm$srun sealed c0 [] c0' ==> buriJitKTerm$ObsT sealed k w c0' c ==>
    buriJitKTerm$ObsT sealed k w c0 c”),
 ("ObsT_anti_io", “!sealed k w t1 c0 c0' c.
    buriJitKTerm$srun sealed c0 t1 c0' ==> buriJitKTerm$ObsT sealed k w c0' c ==>
    ObsTr sealed k w t1 c0 c”),
 ("ObsT_step", “!sealed k w c0 c.
    nonterm sealed c ==>
    (!l c1. step_r (jit_rules_nr sealed) jit_profile c l c1 ==>
      ObsTr sealed k w (trace_of l) c0 c1) ==>
    buriJitKTerm$ObsT sealed (SUC k) w c0 c”),
 ("ObsT_fwd", “!sealed k w c0 c l c1.
    buriJitKTerm$ObsT sealed (SUC k) w c0 c ==>
    step_r (jit_rules_nr sealed) jit_profile c l c1 ==>
    ObsTr sealed k w (trace_of l) c0 c1”),
("step_r_cases", ``!sealed c l c1. step_r (jit_rules_nr sealed) jit_profile c l c1 ==>
 (next_r (jit_rules_nr sealed) jit_profile c = MTau c1 /\ l = Tau) \/
 (?q kk r. next_r (jit_rules_nr sealed) jit_profile c = MIO q kk /\ l = Obs (EvIO q r) /\ c1 = kk r) \/
 (?r x. running_state c /\ (jit_rules_nr sealed).resource_exn r = SOME x /\ l = Tau /\ c1 = <|ctl := Throw x; kont := c.kont; mem := c.mem|>)``),
("ObsT_running", ``!sealed k w c0 c. running_state c0 ==> nonterm sealed c ==>
 (!x. buriJitKTerm$ObsT sealed k w (<|ctl := Throw x; kont := c0.kont; mem := c0.mem|>) (<|ctl := Throw x; kont := c.kont; mem := c.mem|>)) ==>
 (!c1. next_r (jit_rules_nr sealed) jit_profile c = MTau c1 ==> ?c0'. buriJitKTerm$srun sealed c0 [] c0' /\ buriJitKTerm$ObsT sealed k w c0' c1) ==>
 (!q kk r. next_r (jit_rules_nr sealed) jit_profile c = MIO q kk ==> ?c0'. buriJitKTerm$srun sealed c0 [EvIO q r] c0' /\ buriJitKTerm$ObsT sealed k w c0' (kk r)) ==>
 buriJitKTerm$ObsT sealed (SUC k) w c0 c``),
("KRel_throw", ``!sealed D k w ks0 ks x s0 s. buriJitKTerm$KRel sealed D k w ks0 ks ==> buriJitKTerm$SRel sealed D k w s0 s ==>
 buriJitKTerm$ObsT sealed k w (<|ctl := Throw x; kont := ks0; mem := s0|>) (<|ctl := Throw x; kont := ks; mem := s|>)``),
("KRel_ret", ``!sealed D k w ks0 ks v0 v s0 s. buriJitKTerm$KRel sealed D k w ks0 ks ==> buriJitKTerm$VRel sealed D k w v0 v ==> buriJitKTerm$SRel sealed D k w s0 s ==>
 buriJitKTerm$ObsT sealed k w (<|ctl := Ret v0; kont := ks0; mem := s0|>) (<|ctl := Ret v; kont := ks; mem := s|>)``),
("resource_match", ``!sealed D k w ctl0 ks0 ks s0 s r x. running_state (<|ctl := ctl0; kont := ks0; mem := s0|>) ==>
 (jit_rules_nr sealed).resource_exn r = SOME x ==> buriJitKTerm$KRel sealed D k w ks0 ks ==> buriJitKTerm$SRel sealed D k w s0 s ==>
 ?c0'. buriJitKTerm$srun sealed (<|ctl := ctl0; kont := ks0; mem := s0|>) [] c0' /\ buriJitKTerm$ObsT sealed k w c0' (<|ctl := Throw x; kont := ks; mem := s|>)``),
("wrong_match", ``!sealed k w c0 c why. c.ctl = Wrong why ==>
 (?c0' why0. buriJitKTerm$srun sealed c0 [] c0' /\ next_r (jit_rules_nr sealed) jit_profile c0' = MWrong why0) ==> buriJitKTerm$ObsT sealed k w c0 c``),
("ERel_apply", ``!sealed D k j w w' r0 e0 r e ks0 ks s0 s. buriJitKTerm$ERel sealed D k w r0 e0 r e ==> (j <= k) ==> buriJitKTerm$wext w w' ==>
 buriJitKTerm$KRel sealed D j w' ks0 ks ==> buriJitKTerm$SRel sealed D j w' s0 s ==> buriJitKTerm$ObsT sealed j w' (<|ctl := Eval r0 e0; kont := ks0; mem := s0|>) (<|ctl := Eval r e; kont := ks; mem := s|>)``),
("ERel_at", ``!sealed D k j w w' r0 e0 r e ks0 ks s0 s. (SUC j <= k) ==> buriJitKTerm$wext w w' ==> buriJitKTerm$ERel sealed D k w r0 e0 r e ==>
 buriJitKTerm$KRel sealed D k w ks0 ks ==> buriJitKTerm$SRel sealed D (SUC j) w' s0 s ==> buriJitKTerm$ObsT sealed j w' (<|ctl := Eval r0 e0; kont := ks0; mem := s0|>) (<|ctl := Eval r e; kont := ks; mem := s|>)``),
("throw_at", ``!sealed D k j w w' ks0 ks x s0 s. (SUC j <= k) ==> buriJitKTerm$wext w w' ==> buriJitKTerm$KRel sealed D k w ks0 ks ==> buriJitKTerm$SRel sealed D (SUC j) w' s0 s ==>
 buriJitKTerm$ObsT sealed j w' (<|ctl := Throw x; kont := ks0; mem := s0|>) (<|ctl := Throw x; kont := ks; mem := s|>)``),
("ret_at", ``!sealed D k j w w' ks0 ks v0 v s0 s. (SUC j <= k) ==> buriJitKTerm$wext w w' ==> buriJitKTerm$KRel sealed D k w ks0 ks ==>
 buriJitKTerm$VRel sealed D (SUC j) w' v0 v ==> buriJitKTerm$SRel sealed D (SUC j) w' s0 s ==> buriJitKTerm$ObsT sealed j w' (<|ctl := Ret v0; kont := ks0; mem := s0|>) (<|ctl := Ret v; kont := ks; mem := s|>)``),
("wext_self", ``!sealed D k w s0 s. buriJitKTerm$SRel sealed D k w s0 s ==> buriJitKTerm$wext w w``),
("Forall2_ERel_mono", ``!sealed D k j w w' r0 r l0 l. (j <= k) ==> buriJitKTerm$wext w w' ==>
 LIST_REL (\a0 a. buriJitKTerm$ERel sealed D k w r0 a0 r a) l0 l ==> LIST_REL (\a0 a. buriJitKTerm$ERel sealed D j w' r0 a0 r a) l0 l``),
("ERel_push", ``!sealed D k w rho0 e0 rho e rho0' e0' rho' e' h0 h.
   (!ks0 s0. next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho0 e0; kont := ks0; mem := s0|> =
     MTau <|ctl := Eval rho0' e0'; kont := h0 ks0; mem := s0|>) ==>
   (!ks s. next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho e; kont := ks; mem := s|> =
     MTau <|ctl := Eval rho' e'; kont := h ks; mem := s|>) ==>
   (!j w' ks0 ks. j < k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$KRel sealed D j w' ks0 ks ==>
     buriJitKTerm$KRel sealed D j w' (h0 ks0) (h ks)) ==>
   (!j w'. j < k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$ERel sealed D j w' rho0' e0' rho' e') ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho e``),
 ("push_jit", ``!f ks ctrl s. buriKLControl$push jit_profile f ks ctrl s = <|ctl := ctrl; kont := f::ks; mem := s|>``),
 ("throw_frame_next", ``!sealed f x ks s. nontrap f ==> next_r (jit_rules_nr sealed) jit_profile <|ctl := Throw x; kont := f::ks; mem := s|> =
   MTau <|ctl := Throw x; kont := ks; mem := s|>``),
 ("ObsT_throw_frame", ``!sealed k w f0 f x ks0 ks s0 s. nontrap f0 ==> nontrap f ==>
   buriJitKTerm$ObsT sealed k w <|ctl := Throw x; kont := ks0; mem := s0|> <|ctl := Throw x; kont := ks; mem := s|> ==>
   buriJitKTerm$ObsT sealed (SUC k) w <|ctl := Throw x; kont := f0::ks0; mem := s0|>
     <|ctl := Throw x; kont := f::ks; mem := s|>``),
 ("KRel_throw_frame", ``!sealed D k w f0 f ks0 ks. buriJitKTerm$KRel sealed D k w ks0 ks ==> nontrap f0 ==> nontrap f ==>
   !j w' x s0 s. j <= k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$SRel sealed D j w' s0 s ==>
   buriJitKTerm$ObsT sealed j w' <|ctl := Throw x; kont := f0::ks0; mem := s0|>
     <|ctl := Throw x; kont := f::ks; mem := s|>``),
 ("KRel_push", ``!sealed D k w f0 f ks0 ks. buriJitKTerm$KRel sealed D k w ks0 ks ==> nontrap f0 ==> nontrap f ==>
   (!j w' v0 v s0 s. j <= k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$VRel sealed D j w' v0 v ==>
     buriJitKTerm$SRel sealed D j w' s0 s ==> buriJitKTerm$ObsT sealed j w'
     <|ctl := Ret v0; kont := f0::ks0; mem := s0|> <|ctl := Ret v; kont := f::ks; mem := s|>) ==>
   buriJitKTerm$KRel sealed D k w (f0::ks0) (f::ks)``),
 ("ret_frame_tau", ``!sealed D k w f0 f ks0 ks. buriJitKTerm$KRel sealed D k w ks0 ks ==> nontrap f0 ==> nontrap f ==>
   (!j w' v0 v s0 s c1. SUC j <= k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$VRel sealed D (SUC j) w' v0 v ==>
     buriJitKTerm$SRel sealed D (SUC j) w' s0 s ==>
     next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := f::ks; mem := s|> = MTau c1 ==>
     ?c0'. buriJitKTerm$srun sealed <|ctl := Ret v0; kont := f0::ks0; mem := s0|> [] c0' /\ buriJitKTerm$ObsT sealed j w' c0' c1) ==>
   (!v s. ?c1. next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := f::ks; mem := s|> = MTau c1) ==>
   buriJitKTerm$KRel sealed D k w (f0::ks0) (f::ks)``),
 ("VRel_asbool", ``!sealed D k w v0 v. buriJitKTerm$VRel sealed D k w v0 v ==> asbool v0 = asbool v``),
 ("VRel_bool", ``!sealed D k w b. buriJitKTerm$VRel sealed D k w (VBool b) (VBool b)``),
 ("next_KLet", ``!sealed v x b rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KLet x b rho::ks; mem := s|> =
   MTau <|ctl := Eval ((x,v)::rho) b; kont := ks; mem := s|>``),
 ("next_KIf", ``!sealed v a b rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KIf a b rho::ks; mem := s|> =
   MTau <|ctl := (case asbool v of SOME T => Eval rho a | SOME F => Eval rho b | NONE => Throw XNotBoolean); kont := ks; mem := s|>``),
 ("next_KCond", ``!sealed v b rest rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KCond b rest rho::ks; mem := s|> =
   MTau <|ctl := (case asbool v of SOME T => Eval rho b | SOME F => Eval rho (ECond rest) | NONE => Throw XNotBoolean); kont := ks; mem := s|>``),
 ("next_KAnd", ``!sealed v b rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KAnd b rho::ks; mem := s|> =
   (case asbool v of
      SOME T => MTau <|ctl := Eval rho b; kont := KAndR::ks; mem := s|>
    | SOME F => MTau <|ctl := Ret (VBool F); kont := ks; mem := s|>
    | NONE => MTau <|ctl := Throw XNotBoolean; kont := ks; mem := s|>)``),
 ("next_KOr", ``!sealed v b rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KOr b rho::ks; mem := s|> =
   (case asbool v of
      SOME T => MTau <|ctl := Ret (VBool T); kont := ks; mem := s|>
    | SOME F => MTau <|ctl := Eval rho b; kont := KOrR::ks; mem := s|>
    | NONE => MTau <|ctl := Throw XNotBoolean; kont := ks; mem := s|>)``),
 ("next_KAndR", ``!sealed v  ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KAndR::ks; mem := s|> =
   MTau <|ctl := (case asbool v of SOME b => Ret (VBool b) | NONE => Throw XNotBoolean); kont := ks; mem := s|>``),
 ("next_KOrR", ``!sealed v  ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KOrR::ks; mem := s|> =
   MTau <|ctl := (case asbool v of SOME b => Ret (VBool b) | NONE => Throw XNotBoolean); kont := ks; mem := s|>``),
("KRel_KLet", ``!sealed defs k w x0 b0 rho0 x b rho ks0 ks.
   buriJitKTerm$KRel sealed defs k w ks0 ks ==>
   (!j w' v0 v. j <= k ==> buriJitKTerm$wext w w' ==> buriJitKTerm$VRel sealed defs j w' v0 v ==>
     buriJitKTerm$ERel sealed defs j w' ((x0,v0)::rho0) b0 ((x,v)::rho) b) ==>
   buriJitKTerm$KRel sealed defs k w (KLet x0 b0 rho0::ks0) (KLet x b rho::ks)``),
 ("KRel_KIf", ``!sealed defs k w a0 b0 rho0 a b rho ks0 ks.
   buriJitKTerm$KRel sealed defs k w ks0 ks ==>
   buriJitKTerm$ERel sealed defs k w rho0 a0 rho a ==>
   buriJitKTerm$ERel sealed defs k w rho0 b0 rho b ==>
   buriJitKTerm$KRel sealed defs k w (KIf a0 b0 rho0::ks0) (KIf a b rho::ks)``),
 ("KRel_KCond", ``!sealed defs k w b0 rest0 rho0 b rest rho ks0 ks.
   buriJitKTerm$KRel sealed defs k w ks0 ks ==>
   buriJitKTerm$ERel sealed defs k w rho0 b0 rho b ==>
   buriJitKTerm$ERel sealed defs k w rho0 (ECond rest0) rho (ECond rest) ==>
   buriJitKTerm$KRel sealed defs k w (KCond b0 rest0 rho0::ks0) (KCond b rest rho::ks)``),
 ("KRel_KAndR", ``!sealed defs k w ks0 ks. buriJitKTerm$KRel sealed defs k w ks0 ks ==>
   buriJitKTerm$KRel sealed defs k w (KAndR::ks0) (KAndR::ks)``),
 ("KRel_KOrR", ``!sealed defs k w ks0 ks. buriJitKTerm$KRel sealed defs k w ks0 ks ==>
   buriJitKTerm$KRel sealed defs k w (KOrR::ks0) (KOrR::ks)``),
 ("KRel_KAnd", ``!sealed defs k w b0 rho0 b rho ks0 ks.
   buriJitKTerm$KRel sealed defs k w ks0 ks ==> buriJitKTerm$ERel sealed defs k w rho0 b0 rho b ==>
   buriJitKTerm$KRel sealed defs k w (KAnd b0 rho0::ks0) (KAnd b rho::ks)``),
 ("KRel_KOr", ``!sealed defs k w b0 rho0 b rho ks0 ks.
   buriJitKTerm$KRel sealed defs k w ks0 ks ==> buriJitKTerm$ERel sealed defs k w rho0 b0 rho b ==>
   buriJitKTerm$KRel sealed defs k w (KOr b0 rho0::ks0) (KOr b rho::ks)``),
 ("next_KTrap_ret", ``!sealed v h rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KTrap h rho::ks; mem := s|> =
   MTau <|ctl := Ret v; kont := ks; mem := s|>``),
 ("next_KTrap_throw", ``!sealed x h rho ks s.
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Throw x; kont := KTrap h rho::ks; mem := s|> =
   MTau <|ctl := Eval rho h; kont := KApply [VExn x]::ks; mem := s|>``),
 ("KRel_KTrap", ``!sealed defs k w h0 rho0 h rho ks0 ks.
   buriJitKTerm$KRel sealed defs k w ks0 ks ==> buriJitKTerm$ERel sealed defs k w rho0 h0 rho h ==>
   (!x. buriJitKTerm$KRel sealed defs k w (KApply [VExn x]::ks0) (KApply [VExn x]::ks)) ==>
   buriJitKTerm$KRel sealed defs k w (KTrap h0 rho0::ks0) (KTrap h rho::ks)``),
 ("swap_sym", ``!sealed c d. swap_ok sealed c d ==> swap_ok sealed d c``),
 ("runs_swap", ``!sealed c d n t c'. swap_ok sealed c d ==>
   buriJitKTerm$runs sealed n c t c' ==>
   (n = 0 /\ c' = c) \/
   (?x. t = [] /\ c' = <|ctl := Throw x; kont := c.kont; mem := c.mem|>) \/
   buriJitKTerm$runs sealed n d t c'``),
("srun_swap", ``!sealed c d t c'. swap_ok sealed c d ==> buriJitKTerm$srun sealed d t c' ==>
    (t = [] /\ c' = d) \/
    (?x. t = [] /\ c' = <|ctl := Throw x; kont := d.kont; mem := d.mem|>) \/
    buriJitKTerm$srun sealed c t c'``),
 ("swap_src", ``!sealed c0 d0 t. swap_ok sealed c0 d0 ==>
    (!v s. buriJitKTerm$srun sealed d0 t <|ctl := Ret v; kont := []; mem := s|> ==>
           buriJitKTerm$srun sealed c0 t <|ctl := Ret v; kont := []; mem := s|>) /\
    (!x s. buriJitKTerm$srun sealed d0 t <|ctl := Throw x; kont := []; mem := s|> ==>
           buriJitKTerm$srun sealed c0 t <|ctl := Throw x; kont := []; mem := s|>) /\
    (!c' why. buriJitKTerm$srun sealed d0 t c' ==>
       next_r (jit_rules_nr sealed) jit_profile c' = MWrong why ==>
       ?c''. buriJitKTerm$srun sealed c0 t c'' /\ next_r (jit_rules_nr sealed) jit_profile c'' = MWrong why)``),
 ("ObsT_swap", ``!sealed k w c0 d0 c d. swap_ok sealed c0 d0 ==> swap_ok sealed c d ==>
    buriJitKTerm$ObsT sealed k w d0 d ==> buriJitKTerm$ObsT sealed k w c0 c``),
 ("AppRel_mono", ``!sealed D k j w w' f0 f ks0 ks. j <= k ==> buriJitKTerm$wext w w' ==>
    AppRel sealed D k w f0 f ks0 ks ==> AppRel sealed D j w' f0 f ks0 ks``),
 ("AppAll_mono", ``!sealed D k j w w' ks0 ks. j <= k ==> buriJitKTerm$wext w w' ==>
    AppAll sealed D k w ks0 ks ==> AppAll sealed D j w' ks0 ks``),
 ("Forall2_rev2", ``!(Q:'a -> 'b -> bool) l1 l2. LIST_REL Q l1 l2 ==> LIST_REL Q (REVERSE l1) (REVERSE l2)``),
 ("KRel_KApply", ``!sealed D k w args0 args ks0 ks.
    buriJitKTerm$KRel sealed D k w ks0 ks ==> AppAll sealed D k w ks0 ks ==>
    LIST_REL (buriJitKTerm$VRel sealed D k w) args0 args ==>
    buriJitKTerm$KRel sealed D k w (KApply args0::ks0) (KApply args::ks)``),
 ("next_KArgs_cons", ``!sealed v fv done a rest rho ks s.
    next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KArgs fv done (a::rest) rho::ks; mem := s|> =
    MTau <|ctl := Eval rho a; kont := KArgs fv (v::done) rest rho::ks; mem := s|>``),
 ("next_KCallArgs_cons", ``!sealed v g done a rest rho ks s.
    next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KCallArgs g done (a::rest) rho::ks; mem := s|> =
    MTau <|ctl := Eval rho a; kont := KCallArgs g (v::done) rest rho::ks; mem := s|>``),
 ("next_KHead_cons", ``!sealed v a rest rho ks s.
    next_r (jit_rules_nr sealed) jit_profile <|ctl := Ret v; kont := KHead (a::rest) rho::ks; mem := s|> =
    MTau <|ctl := Eval rho a; kont := KArgs v [] rest rho::ks; mem := s|>``),
 ("KRel_KArgs", ``!sealed D rest0 rest k w fv0 fv done0 done rho0 rho ks0 ks.
    buriJitKTerm$KRel sealed D k w ks0 ks ==> AppRel sealed D k w fv0 fv ks0 ks ==>
    LIST_REL (buriJitKTerm$VRel sealed D k w) done0 done ==>
    LIST_REL (\a0 a. buriJitKTerm$ERel sealed D k w rho0 a0 rho a) rest0 rest ==>
    buriJitKTerm$KRel sealed D k w (KArgs fv0 done0 rest0 rho0::ks0) (KArgs fv done rest rho::ks)``),
 ("KRel_KHead", ``!sealed D k w args0 args rho0 rho ks0 ks.
    buriJitKTerm$KRel sealed D k w ks0 ks ==> AppAll sealed D k w ks0 ks ==>
    LIST_REL (\a0 a. buriJitKTerm$ERel sealed D k w rho0 a0 rho a) args0 args ==>
    buriJitKTerm$KRel sealed D k w (KHead args0 rho0::ks0) (KHead args rho::ks)``),
("KRel_KCallArgs", “!sealed D rest0 rest k w g done0 done rho0 rho ks0 ks.
   KRel sealed D k w ks0 ks ==>
   AppRel sealed D k w (buriKLValue$VPartial g []) (buriKLValue$VPartial g []) ks0 ks ==>
   LIST_REL (VRel sealed D k w) done0 done ==>
   LIST_REL (\a0 a. ERel sealed D k w rho0 a0 rho a) rest0 rest ==>
   KRel sealed D k w (KCallArgs g done0 rest0 rho0 :: ks0) (KCallArgs g done rest rho :: ks)”),
 ("ERel_anti", “!sealed D k w rho0 e0 rho e.
   (!j w' ks0 s0 s. j <= k ==> wext w w' ==> SRel sealed D j w' s0 s ==>
     ?rho0' e0' s0'.
       srun sealed <|ctl := Eval rho0 e0; kont := ks0; mem := s0|> []
                   <|ctl := Eval rho0' e0'; kont := ks0; mem := s0'|> /\
       SRel sealed D j w' s0' s /\ ERel sealed D j w' rho0' e0' rho e) ==>
   ERel sealed D k w rho0 e0 rho e”),
 ("ERel_anti_same", “!sealed D k w rho0 e0 rho0' e0' rho e.
   (!ks0 s0. srun sealed <|ctl := Eval rho0 e0; kont := ks0; mem := s0|> []
                         <|ctl := Eval rho0' e0'; kont := ks0; mem := s0|>) ==>
   ERel sealed D k w rho0' e0' rho e ==> ERel sealed D k w rho0 e0 rho e”),
 ("sval_next", “!sealed rho a v ks s. sval rho a = SOME v ==>
   next_r (jit_rules_nr sealed) jit_profile <|ctl := Eval rho a; kont := ks; mem := s|> =
     MTau <|ctl := Ret v; kont := ks; mem := s|>”),
 ("ERel_anti_let", “!sealed D k w x a0 b0 v0 rho0 rho e. sval rho0 a0 = SOME v0 ==>
   ERel sealed D k w ((x,v0)::rho0) b0 rho e ==> ERel sealed D k w rho0 (ELet x a0 b0) rho e”),
 ("ERel_anti_if", “!sealed D k w c0 a0 b0 bv rho0 rho e. sval rho0 c0 = SOME (VBool bv) ==>
   ERel sealed D k w rho0 (if bv then a0 else b0) rho e ==>
   ERel sealed D k w rho0 (EIf c0 a0 b0) rho e”),
 ("ERel_anti_cond", “!sealed D k w c0 b0 rest0 bv rho0 rho e. sval rho0 c0 = SOME (VBool bv) ==>
   ERel sealed D k w rho0 (if bv then b0 else ECond rest0) rho e ==>
   ERel sealed D k w rho0 (ECond ((c0,b0)::rest0)) rho e”),
 ("ERel_anti_type", “!sealed D k w a0 rho0 rho e.
   ERel sealed D k w rho0 a0 rho e ==> ERel sealed D k w rho0 (EType a0) rho e”),
 ("call_named_user", “!sealed f ps b args ks s.
   buriKLValue$lookup f s.gfuns = SOME (FUser ps b) ==> LENGTH args = LENGTH ps ==>
   call_named_r (jit_rules_nr sealed) jit_profile f args ks s =
     MTau <|ctl := Eval (ZIP (ps,args)) b; kont := ks; mem := s|>”),
 ("srun_callargs", “!sealed f rho rest vs done v ks s c'.
   LIST_REL (\a u. sval rho a = SOME u) rest vs ==>
   call_named_r (jit_rules_nr sealed) jit_profile f (REVERSE done ++ (v::vs)) ks s = MTau c' ==>
   srun sealed <|ctl := Ret v; kont := KCallArgs f done rest rho :: ks; mem := s|> [] c'”),
 ("ERel_anti_call", “!sealed D k w f ps b0 args vs rho0 rho e.
   MEM (f,FUser ps b0) D ==> LIST_REL (\a u. sval rho0 a = SOME u) args vs ==>
   LENGTH vs = LENGTH ps ==> ERel sealed D k w (ZIP (ps,vs)) b0 rho e ==>
   ERel sealed D k w rho0 (ECall f args) rho e”),
 ("SRel_with_cell", “!sealed D k w s0 s.
   SRel sealed D k w s0 s ==> SRel sealed D k w (with_cell s0) s”),
("ERel_anti_app_lam", ``!sealed D k w x b0 a0 v0 rho0 rho e.
    sval rho0 a0 = SOME v0 ==>
    (!l. ERel sealed D k w ((x,v0)::(id_key,VVec l)::rho0) b0 rho e) ==>
    ERel sealed D k w rho0 (EApp (ELam x b0) [a0]) rho e``),
 ("GVal_ptrs", ``!w v0 v. GVal w v0 v ==>
    LIST_REL (\l0 l. MEM (l0,l) w) (vptrs v0) (vptrs v)``),
 ("VRel_ptrs", ``!sealed D k w v0 v. VRel sealed D k w v0 v ==>
    LIST_REL (\l0 l. MEM (l0,l) w) (vptrs v0) (vptrs v)``),
 ("Forall2_in_l", ``!(Q:'a -> 'b -> bool) l1 l2 x. LIST_REL Q l1 l2 ==>
    MEM x l1 ==> ?y. MEM y l2 /\ Q x y``),
 ("Forall2_in_r", ``!(Q:'a -> 'b -> bool) l1 l2 y. LIST_REL Q l1 l2 ==>
    MEM y l2 ==> ?x. MEM x l1 /\ Q x y``),
 ("len_map", ``!(f:'a -> 'b) l. LENGTH (MAP f l) = LENGTH l``),
 ("len_seq", ``!n (m:num). LENGTH (GENLIST (\i. m + i) n) = n``),
 ("below_length", ``!(locs:num list) n. ALL_DISTINCT locs ==>
    (!l. MEM l locs ==> l < n) ==> LENGTH locs <= n``),
 ("world_closed", ``!sealed D k w s0 s. SRel sealed D k w s0 s ==>
    closed_set s0.heap (MAP FST w) /\ closed_set s.heap (MAP SND w) /\
    ALL_DISTINCT (MAP FST w) /\ ALL_DISTINCT (MAP SND w) /\
    LENGTH (MAP FST w) = LENGTH (MAP SND w) /\
    (!l0. MEM l0 (MAP FST w) ==> l0 < LENGTH s0.heap) /\
    (!l. MEM l (MAP SND w) ==> l < LENGTH s.heap) /\
    LENGTH w <= LENGTH s0.heap /\ LENGTH w <= LENGTH s.heap``),
 ("dptr_vptrs", ``!A v. (!l. MEM l (vptrs v) ==> A l) ==> dptr A v``),
 ("world_closed_alloc", ``!sealed D k w s0 s. SRel sealed D k w s0 s ==>
    closed_alloc s0.heap (MAP FST w) /\ closed_alloc s.heap (MAP SND w)``),
 ("prim_gfuns", ``!sealed p args s.
    case prim_rule_r (jit_rules_nr sealed) jit_profile p args s of
      PDone out => pgf s out
    | PIO _ kk => (!r. pgf s (kk r))``),
("pout_config_gf", ``!out rest ks s. pgf s out ==>
   (pout_config jit_profile out rest ks s).mem.gfuns = s.gfuns``),
 ("jit_port_prim_none", ``!sealed g. (jit_rules_nr sealed).port_prim g = NONE``),
 ("call_gf", ``!sealed g args ks s.
   move_gf s (call_named_r (jit_rules_nr sealed) jit_profile g args ks s)``),
 ("apply_gf", ``!sealed f args ks s.
   move_gf s (apply_value_r (jit_rules_nr sealed) jit_profile f args ks s)``),
 ("move_gf_gfd", ``!sealed s m. move_gf s m ==> move_gfd sealed s m``),
 ("next_gfd", ``!sealed c. move_gfd sealed c.mem (next_r (jit_rules_nr sealed) jit_profile c)``),
 ("step_gfd", ``!sealed c l c'. step_r (jit_rules_nr sealed) jit_profile c l c' ==>
   gfd sealed c.mem c'.mem``),
 ("sealed_step", ``!sealed c l c' f. step_r (jit_rules_nr sealed) jit_profile c l c' ==>
   MEM f sealed ==> buriKLValue$lookup f c'.mem.gfuns = buriKLValue$lookup f c.mem.gfuns``),
 ("sealed_stable", ``!sealed. buriJitKTerm$sealed_stable_statement sealed``),
 ("storehas_stable", ``!sealed D. buriJitKTerm$storehas_stable_statement sealed D``),
 ("SRel_wext_refuted", ``!sealed k. ~(!w w' s0 s. buriJitKTerm$wext w w' ==>
   buriJitKTerm$SRel sealed [] k w s0 s ==> buriJitKTerm$SRel sealed [] k w' s0 s)``),
 ("ObsT_wext_refuted", ``!sealed. ~(!k w w' c0 c. buriJitKTerm$wext w w' ==>
   buriJitKTerm$ObsT sealed k w c0 c ==> buriJitKTerm$ObsT sealed k w' c0 c)``),
 ("SRel_lok_refuted", ``!sealed. ~(!k w s0 s. buriJitKTerm$SRel sealed [] k w s0 s ==>
   !p xs. MEM p (MAP FST w) ==> p < LENGTH s0.heap /\ EL p s0.heap = xs ==>
   buriKLValue$lok (LENGTH s0.heap) xs)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if List.exists (fn n => n = id) ["Forall2_rev2","Forall2_in_l","Forall2_in_r","len_map"] then 2 else 0)
 then print ("BURI_GOAL JitKTermBase.JitKTermBase." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKTermBase.JitKTermBase." goals;
val _ = export_theory();
