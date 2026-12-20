open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory optionTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLPortTheory buriJitProfileTheory buriJitLowerRelTheory
     buriJitLowerKontTheory buriJitLowerPrimTheory buriJitLowerStepTheory
     buriJitLowerThmTheory buriJitLowerCheckTheory;
val _ = numLib.prefer_num();
val _ = new_theory "buriJitKRef";

Inductive runs:
 (!sealed c. runs sealed 0 c [] c) /\
 (!sealed n c l c1 t c2. step_r (jit_rules sealed) jit_profile c l c1 /\
    runs sealed n c1 t c2 ==> runs sealed (SUC n) c (trace_of l ++ t) c2)
End

Definition srun_def:
 srun sealed c t c' <=> star (step_r (jit_rules sealed) jit_profile) c t c'
End

Type world = “:(num # num) list”

Definition wf_world_def:
 wf_world (w:world) <=> ALL_DISTINCT (MAP FST w) /\ ALL_DISTINCT (MAP SND w)
End
Definition wext_def:
 wext w w' <=> (!p. MEM p w ==> MEM p w') /\ wf_world w'
End
val _ = hide "same_id";
Definition same_id_def:
 same_id (w:world) r0 r <=>
   case (closure_id r0,closure_id r) of
     (SOME l0,SOME l) => MEM (l0,l) w
   | (NONE,NONE) => T
   | _ => F
End
Definition StoreHas_def:
 StoreHas D s <=> !f d. MEM (f,d) D ==> buriKLValue$lookup f s.gfuns = SOME d
End

(* The auxiliary predicate is the local list recursion in the VPartial case. *)
Inductive GVal:
 (!w a. GVal w (VNum a) (VNum a)) /\
 (!w a. GVal w (VSym a) (VSym a)) /\
 (!w a. GVal w (VBool a) (VBool a)) /\
 (!w a. GVal w (VStr a) (VStr a)) /\
 (!w. GVal w VNil VNil) /\
 (!w a0 a tail0 d. GVal w a0 a /\ GVal w tail0 d ==> GVal w (VCons a0 tail0) (VCons a d)) /\
 (!w l0 l. MEM (l0,l) w ==> GVal w (VVec l0) (VVec l)) /\
 (!w h. GVal w (VStream h) (VStream h)) /\
 (!w x0 body0 r0 x b r. same_id w r0 r ==> GVal w (VLam x0 body0 r0) (VLam x b r)) /\
 (!w body0 r0 b r. same_id w r0 r ==> GVal w (VFrozen body0 r0) (VFrozen b r)) /\
 (!w f xs ys. GVal_args w xs ys ==> GVal w (VPartial f xs) (VPartial f ys)) /\
 (!w x. GVal w (VExn x) (VExn x)) /\
 (!w. GVal_args w [] []) /\
 (!w x y xs ys. GVal w x y /\ GVal_args w xs ys ==> GVal_args w (x::xs) (y::ys))
End

Definition GStore_def:
 GStore w s0 s <=>
   s0.gfuns = s.gfuns /\
   LIST_REL (\p0 p. FST p0 = FST p /\ GVal w (SND p0) (SND p)) s0.gvals s.gvals /\
   (!l0 l. MEM (l0,l) w ==> l0 < LENGTH s0.heap /\ l < LENGTH s.heap /\
      LIST_REL (GVal w) (EL l0 s0.heap) (EL l s.heap))
End

Definition ObsT_def:
 ObsT sealed k w c0 c <=>
  !n t c'. n < k ==> runs sealed n c t c' ==>
   (!v s. c' = <|ctl := Ret v; kont := []; mem := s|> ==> ?v0 s0 w'.
     srun sealed c0 t <|ctl := Ret v0; kont := []; mem := s0|> /\
     wext w w' /\ GVal w' v0 v /\ GStore w' s0 s) /\
   (!x s. c' = <|ctl := Throw x; kont := []; mem := s|> ==> ?s0 w'.
     srun sealed c0 t <|ctl := Throw x; kont := []; mem := s0|> /\
     wext w w' /\ GStore w' s0 s) /\
   (!why. next_r (jit_rules sealed) jit_profile c' = MWrong why ==> ?c0' why0.
     srun sealed c0 t c0' /\ next_r (jit_rules sealed) jit_profile c0' = MWrong why0)
End


Definition SRel_with_def:
 SRel_with defs V1 w s0 s <=>
   wf_world w /\ StoreHas defs s0 /\ StoreHas defs s /\ s0.gfuns = s.gfuns /\
   LIST_REL (\p0 p. FST p0 = FST p /\ V1 w (SND p0) (SND p)) s0.gvals s.gvals /\
   (!l0 l. MEM (l0,l) w ==>
     l0 < LENGTH s0.heap /\ l < LENGTH s.heap /\
     LIST_REL (V1 w) (EL l0 s0.heap) (EL l s.heap))
End

Definition EnvRel_with_def:
 EnvRel_with (V1:world -> value -> value -> bool) w g rho0 rho <=>
   !x. MEM x g ==> ?v0 v. lookup x rho0 = SOME v0 /\ lookup x rho = SOME v /\ V1 w v0 v
End

Definition KRel_with_def:
 KRel_with sealed defs vr (k:num) w k0 k1 <=>
   !j. j <= k ==> !w'. wext w w' ==>
    (!v0 v s0 s. vr j w' v0 v ==> SRel_with defs (vr j) w' s0 s ==>
      ObsT sealed j w' <|ctl := Ret v0; kont := k0; mem := s0|>
                       <|ctl := Ret v; kont := k1; mem := s|>) /\
    (!x s0 s. SRel_with defs (vr j) w' s0 s ==>
      ObsT sealed j w' <|ctl := Throw x; kont := k0; mem := s0|>
                       <|ctl := Throw x; kont := k1; mem := s|>)
End

Definition ERel_with_def:
 ERel_with sealed defs vr (k:num) w rho0 e0 rho e <=>
   !j. j <= k ==> !w'. wext w w' ==>
    !k0 k1. KRel_with sealed defs vr j w' k0 k1 ==>
     !s0 s. SRel_with defs (vr j) w' s0 s ==>
      ObsT sealed j w' <|ctl := Eval rho0 e0; kont := k0; mem := s0|>
                       <|ctl := Eval rho e; kont := k1; mem := s|>
End

Definition VBody_def:
 (VBody sealed defs vr (k:num) w v0 v =
   case (v0,v) of
     (VNum a,VNum b) => a = b
   | (VSym a,VSym b) => a = b
   | (VBool a,VBool b) => a = b
   | (VStr a,VStr b) => a = b
   | (VNil,VNil) => T
   | (VCons a0 tail0,VCons a d) =>
       VBody sealed defs vr k w a0 a /\ VBody sealed defs vr k w tail0 d
   | (VVec l0,VVec l) => MEM (l0,l) w
   | (VStream h0,VStream h) => h0 = h
   | (VLam x0 body0 r0,VLam x b r) => same_id w r0 r /\
       (!j. j < k ==> !w'. wext w w' ==> !a0 a. vr j w' a0 a ==>
         ERel_with sealed defs vr j w' ((x0,a0)::r0) body0 ((x,a)::r) b)
   | (VFrozen body0 r0,VFrozen b r) => same_id w r0 r /\
       (!j. j < k ==> !w'. wext w w' ==> ERel_with sealed defs vr j w' r0 body0 r b)
   | (VPartial f0 args0,VPartial f args) =>
       f0 = f /\ VBody_args sealed defs vr k w args0 args
   | (VExn x0,VExn x) => x0 = x
   | _ => F) /\
 (VBody_args sealed defs vr k w xs0 xs =
   case (xs0,xs) of
     ([],[]) => T
   | (x0::r0,x::r) => VBody sealed defs vr k w x0 x /\ VBody_args sealed defs vr k w r0 r
   | _ => F)
Termination
 WF_REL_TAC `measure (λz. case z of
    INL (_,_,_,_,_,v0,_) => value_size v0
  | INR (_,_,_,_,_,xs0,_) => value3_size xs0)` >>
 simp [value_size_def] >> rw [] >> simp [value_size_def]
End

Definition VRelF_def:
 (VRelF sealed defs 0 (j:num) = VBody sealed defs (\i w a b. F) 0) /\
 (VRelF sealed defs (SUC k) j =
   if j <= k then VRelF sealed defs k j else VBody sealed defs (VRelF sealed defs k) (SUC k))
End
Definition VRel_def:
 VRel sealed defs k = VRelF sealed defs k k
End
Definition SRel_def:
 SRel sealed defs k = SRel_with defs (VRel sealed defs k)
End
Definition KRel_def:
 KRel sealed defs k = KRel_with sealed defs (VRelF sealed defs k) k
End
Definition ERel_def:
 ERel sealed defs k = ERel_with sealed defs (VRelF sealed defs k) k
End
Definition KRef_def:
 KRef sealed defs g e0 e <=>
   !k w rho0 rho. wf_world w ==> EnvRel_with (VRel sealed defs k) w g rho0 rho ==>
     ERel sealed defs k w rho0 e0 rho e
End

Definition ns_stage0_def:
 ns_stage0 = of_string "stage0.lower."
End
Definition ns_runtime_def:
 ns_runtime = of_string "shen-jit.lower."
End
Definition lowerer_prefixes_def:
 lowerer_prefixes ns = MAP (\p. ns ++ of_string p) ["else";"exception";"arg";"head";"partial"]
End
Definition lowerer_fixed_def:
 lowerer_fixed ns = [ns ++ of_string "inlining"; id_key]
End
Definition prefixb_def:
 (prefixb ([]:num list) t = T) /\
 (prefixb (a::p) (b::t) = (a = b /\ prefixb p t)) /\
 (prefixb (a::p) [] = F)
End
Definition digitb_def:
 digitb (c:num) = (48 <= c /\ c <= 57)
End
Definition fresh_shape_def:
 fresh_shape p x = (prefixb p x /\ LENGTH x <> LENGTH p /\ EVERY digitb (DROP (LENGTH p) x))
End
Definition reserved_def:
 reserved ns x = (EXISTS (\p. fresh_shape p x) (lowerer_prefixes ns) \/ EXISTS (text_eqb x) (lowerer_fixed ns))
End
Definition names_def:
 (names (ESym x) = [x]) /\
 (names (EVar x) = [x]) /\
 (names (ELet x a b) = x::(names a ++ names b)) /\
 (names (EAnd a b) = names a ++ names b) /\
 (names (EOr a b) = names a ++ names b) /\
 (names (ETrap a b) = names a ++ names b) /\
 (names (EIf c a b) = names c ++ names a ++ names b) /\
 (names (ECond cl) = names_cl cl) /\
 (names (EType a) = names a) /\
 (names (ELam x a) = x::names a) /\
 (names (EFreeze a) = names a) /\
 (names (EDefun f ps a) = f::(ps ++ names a)) /\
 (names (EApp h args) = names h ++ names_es args) /\
 (names (ECall f args) = f::names_es args) /\
 (names _ = []) /\
 (names_cl [] = []) /\
 (names_cl ((c,b)::cs) = names c ++ names b ++ names_cl cs) /\
 (names_es [] = []) /\
 (names_es (a::es) = names a ++ names_es es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition D_bodies_def:
 D_bodies (D:(num list # fundef) list) =
   FLAT (MAP (\p. case SND p of FUser ps b => [b] | FPrim _ => []) D)
End
Definition fresh_ok_def:
 fresh_ok ns es = EVERY (\e. EVERY (\x. ~reserved ns x) (names e)) es
End
Definition binders_def:
 (binders (ELet x a b) = x::(binders a ++ binders b)) /\
 (binders (EAnd a b) = binders a ++ binders b) /\
 (binders (EOr a b) = binders a ++ binders b) /\
 (binders (ETrap a b) = binders a ++ binders b) /\
 (binders (EIf c a b) = binders c ++ binders a ++ binders b) /\
 (binders (ECond cl) = binders_cl cl) /\
 (binders (EType a) = binders a) /\
 (binders (ELam x a) = x::binders a) /\
 (binders (EFreeze a) = binders a) /\
 (binders (EDefun f ps a) = ps ++ binders a) /\
 (binders (EApp h args) = binders h ++ binders_es args) /\
 (binders (ECall f args) = binders_es args) /\
 (binders _ = []) /\
 (binders_cl [] = []) /\
 (binders_cl ((c,b)::cs) = binders c ++ binders b ++ binders_cl cs) /\
 (binders_es [] = []) /\
 (binders_es (a::es) = binders a ++ binders_es es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition no_keyword_binders_def:
 no_keyword_binders e = EVERY (\x. ~keyword x) (binders e)
End
Definition D_wf_def:
 D_wf sealed (D:(num list # fundef) list) =
   (EVERY (\p. MEM (FST p) sealed) D /\ ALL_DISTINCT (MAP FST D))
End
Definition D_compiled_def:
 D_compiled D cs = EVERY (\p. case SND p of
   FUser ps b => (case buriKLValue$lookup (FST p) cs of SOME c => check_fn c ps b | NONE => F)
   | FPrim _ => T) D
End
Definition scoped_def:
 (scoped g (EVar x) = bound g x) /\
 (scoped g (ELam x b) = scoped (x::g) b) /\
 (scoped g (ELet x a b) = (scoped g a /\ scoped (x::g) b)) /\
 (scoped g (EIf c a b) = (scoped g c /\ scoped g a /\ scoped g b)) /\
 (scoped g (EAnd a b) = (scoped g a /\ scoped g b)) /\
 (scoped g (EOr a b) = (scoped g a /\ scoped g b)) /\
 (scoped g (ETrap a b) = (scoped g a /\ scoped g b)) /\
 (scoped g (ECond cl) = scoped_cl g cl) /\
 (scoped g (EFreeze b) = scoped g b) /\
 (scoped g (EType b) = scoped g b) /\
 (scoped g (EDefun f ps b) = scoped ps b) /\
 (scoped g (EApp h args) = (scoped g h /\ scoped_es g args)) /\
 (scoped g (ECall f args) = scoped_es g args) /\
 (scoped g _ = T) /\
 (scoped_cl g [] = T) /\
 (scoped_cl g ((c,b)::cs) = (scoped g c /\ scoped g b /\ scoped_cl g cs)) /\
 (scoped_es g [] = T) /\
 (scoped_es g (a::es) = (scoped g a /\ scoped_es g es))
Termination
 WF_REL_TAC `measure (\z. case z of INL (g,e) => expr_size e | INR (INL (g,cs)) => expr1_size cs | INR (INR (g,es)) => expr3_size es)` >>
 simp [expr_size_def]
End
Definition id_world_def:
 id_world (s:store) = (GENLIST (\l. (l,l)) (LENGTH s.heap) : world)
End

Definition fresh_ok_spec_statement_def:
 fresh_ok_spec_statement <=>
   !ns es. fresh_ok ns es = T <=>
     !e x. MEM e es ==> MEM x (names e) ==> reserved ns x = F
End

Definition no_keyword_binders_spec_statement_def:
 no_keyword_binders_spec_statement <=>
   !e. no_keyword_binders e = T <=>
     !x. MEM x (binders e) ==> buriKLParse$keyword x = F
End

Definition D_compiled_spec_statement_def:
 D_compiled_spec_statement D <=>
   !cs. D_compiled D cs = T ==>
     !f ps b. MEM (f,FUser ps b) D ==>
       ?c. buriKLValue$lookup f cs = SOME c /\ CompFn c ps b
End

Definition eq_budget_statement_def:
 eq_budget_statement sealed <=>
   !pf h d a b.
     (!x y. num_cmp pf PEqual x y = num_cmp pf PEqual y x) ==>
     (!x y z. num_cmp pf PEqual x y = T ==> num_cmp pf PEqual y z = T ==>
              num_cmp pf PEqual x z = T) ==>
     EVERY (lok (LENGTH h)) h ==> vok (LENGTH h) a ==> vok (LENGTH h) b ==>
     SUC (LENGTH h) <= d ==>
     eq_depth_r (jit_rules sealed) pf h d a b = kl_eq_r (jit_rules sealed) pf h a b
End

Definition jit_eq_per_statement_def:
 jit_eq_per_statement <=>
   (!x y. num_cmp jit_profile PEqual x y = num_cmp jit_profile PEqual y x) /\
   (!x y z. num_cmp jit_profile PEqual x y = T ==> num_cmp jit_profile PEqual y z = T ==>
            num_cmp jit_profile PEqual x z = T)
End

Definition sealed_stable_statement_def:
 sealed_stable_statement sealed <=>
   !c t c' f. srun sealed c t c' ==> MEM f sealed ==>
     buriKLValue$lookup f c'.mem.gfuns = buriKLValue$lookup f c.mem.gfuns
End

Definition storehas_stable_statement_def:
 storehas_stable_statement sealed D <=>
   !c t c'. D_wf sealed D ==> srun sealed c t c' ==> StoreHas D c.mem ==> StoreHas D c'.mem
End

Definition VRelF_index_statement_def:
 VRelF_index_statement sealed D <=>
   !k j. j <= k ==> VRelF sealed D k j = VRel sealed D j
End

Definition VRel_down_statement_def:
 VRel_down_statement sealed D <=>
   !k j w v0 v. j <= k ==> VRel sealed D k w v0 v ==> VRel sealed D j w v0 v
End

Definition VRel_wext_statement_def:
 VRel_wext_statement sealed D <=>
   !k w w' v0 v. wext w w' ==> VRel sealed D k w v0 v ==> VRel sealed D k w' v0 v
End

Definition ERel_down_statement_def:
 ERel_down_statement sealed D <=>
   !k j w rho0 e0 rho e. j <= k ==>
     ERel sealed D k w rho0 e0 rho e ==> ERel sealed D j w rho0 e0 rho e
End

Definition VRel_ground_statement_def:
 VRel_ground_statement sealed D <=>
   !k w v0 v. VRel sealed D k w v0 v ==> GVal w v0 v
End

Definition SRel_ground_statement_def:
 SRel_ground_statement sealed D <=>
   !k w s0 s. SRel sealed D k w s0 s ==> GStore w s0 s
End

Definition compose_world_def:
 compose_world (w1 : (num # num) list) (w2 : (num # num) list) =
   FLAT (MAP (\p. MAP (\q. (FST p, SND q))
                      (FILTER (\q. SND p = FST q) w2)) w1)
End

Definition GVal_trans_statement_def:
 GVal_trans_statement <=>
   !w1 w2 a b c. wf_world w1 ==> wf_world w2 ==> GVal w1 a b ==> GVal w2 b c ==>
     GVal (compose_world w1 w2) a c /\ wf_world (compose_world w1 w2)
End

Definition GStore_trans_statement_def:
 GStore_trans_statement <=>
   !w1 w2 s0 s1 s. wf_world w1 ==> wf_world w2 ==> GStore w1 s0 s1 ==>
     GStore w2 s1 s ==> GStore (compose_world w1 w2) s0 s
End

Definition KRel_top_statement_def:
 KRel_top_statement sealed D <=>
   !k w. wf_world w ==> KRel sealed D k w [] []
End

Definition EnvRelAll_def:
 EnvRelAll sealed D k w (rho0 : ((num list) # value) list) (rho : ((num list) # value) list) <=>
   LIST_REL (\p0 p. FST p0 = FST p /\ VRel sealed D k w (SND p0) (SND p)) rho0 rho
End

Definition fundamental_statement_def:
 fundamental_statement sealed D <=>
   !k w rho0 rho e. D_wf sealed D ==> wf_world w ==> EnvRelAll sealed D k w rho0 rho ==>
     ERel sealed D k w rho0 e rho e
End

Definition KRef_refl_statement_def:
 KRef_refl_statement sealed D <=>
   !g e. D_wf sealed D ==> scoped g e = T ==> KRef sealed D g e e
End

Definition store_refl_statement_def:
 store_refl_statement sealed D <=>
   !k s. D_wf sealed D ==> StoreHas D s ==> store_ok s ==> SRel sealed D k (id_world s) s s
End

Definition compat_lit_statement_def:
 compat_lit_statement sealed D <=>
   !g e v. lit_val e = SOME v ==> KRef sealed D g e e
End

Definition compat_var_statement_def:
 compat_var_statement sealed D <=>
   !g x. MEM x g ==> KRef sealed D g (EVar x) (EVar x)
End


Definition compat_let_statement_def:
  compat_let_statement sealed D <=>
    !g x a0 a body0 b.
    KRef sealed D g a0 a ==>
    KRef sealed D (x :: g) body0 b ==>
    KRef sealed D g (ELet x a0 body0) (ELet x a b)
End

Definition compat_if_statement_def:
  compat_if_statement sealed D <=>
    !g c0 c a0 a body0 b.
    KRef sealed D g c0 c ==>
    KRef sealed D g a0 a ==>
    KRef sealed D g body0 b ==>
    KRef sealed D g (EIf c0 a0 body0) (EIf c a b)
End

Definition compat_and_statement_def:
  compat_and_statement sealed D <=>
    !g a0 a body0 b.
    KRef sealed D g a0 a ==>
    KRef sealed D g body0 b ==>
    KRef sealed D g (EAnd a0 body0) (EAnd a b)
End

Definition compat_or_statement_def:
  compat_or_statement sealed D <=>
    !g a0 a body0 b.
    KRef sealed D g a0 a ==>
    KRef sealed D g body0 b ==>
    KRef sealed D g (EOr a0 body0) (EOr a b)
End

Definition compat_cond_statement_def:
  compat_cond_statement sealed D <=>
    !g cl0 cl.
    LIST_REL (\p0 p. KRef sealed D g (FST p0) (FST p) /\
                       KRef sealed D g (SND p0) (SND p)) cl0 cl ==>
    KRef sealed D g (ECond cl0) (ECond cl)
End

Definition compat_type_statement_def:
  compat_type_statement sealed D <=>
    !g a0 a.
    KRef sealed D g a0 a ==>
    KRef sealed D g (EType a0) (EType a)
End

Definition compat_trap_statement_def:
  compat_trap_statement sealed D <=>
    !g a0 a h0 h.
    D_wf sealed D ==>
    KRef sealed D g a0 a ==>
    KRef sealed D g h0 h ==>
    KRef sealed D g (ETrap a0 h0) (ETrap a h)
End

Definition compat_lambda_statement_def:
  compat_lambda_statement sealed D <=>
    !g x body0 b.
    KRef sealed D (x :: g) body0 b ==>
    KRef sealed D g (ELam x body0) (ELam x b)
End

Definition compat_freeze_statement_def:
  compat_freeze_statement sealed D <=>
    !g body0 b.
    KRef sealed D g body0 b ==>
    KRef sealed D g (EFreeze body0) (EFreeze b)
End

Definition compat_call_statement_def:
  compat_call_statement sealed D <=>
    !g f as0 as1.
    D_wf sealed D ==>
    LIST_REL (KRef sealed D g) as0 as1 ==>
    KRef sealed D g (ECall f as0) (ECall f as1)
End

Definition compat_app_statement_def:
  compat_app_statement sealed D <=>
    !g h0 h as0 as1.
    D_wf sealed D ==>
    KRef sealed D g h0 h ==>
    LIST_REL (KRef sealed D g) as0 as1 ==>
    KRef sealed D g (EApp h0 as0) (EApp h as1)
End

Definition compat_defun_statement_def:
  compat_defun_statement sealed D <=>
    !g f ps b.
    D_wf sealed D ==>
    KRef sealed D g (EDefun f ps b) (EDefun f ps b)
End

Definition KRef_scope_statement_def:
  KRef_scope_statement sealed D <=>
    !g g' e0 e.
    (!x. MEM x g ==> MEM x g') ==>
    KRef sealed D g e0 e ==>
    KRef sealed D g' e0 e
End


Inductive fo:
 (!n. fo (buriKLValue$VNum n)) /\
 (!x. fo (buriKLValue$VSym x)) /\
 (!b. fo (buriKLValue$VBool b)) /\
 (!t. fo (buriKLValue$VStr t)) /\
 fo buriKLValue$VNil /\
 (!a d. fo a /\ fo d ==> fo (buriKLValue$VCons a d))
End

Definition adequacy_statement_def:
 adequacy_statement sealed D <=>
 !g e0 e rho s.
 D_wf sealed D ==> KRef sealed D g e0 e ==> EVERY (\p. fo (SND p)) rho ==>
 (!x. MEM x g ==> ?v. buriKLValue$lookup x rho = SOME v) ==>
 StoreHas D s ==> store_ok s ==>
 (!v s'. srun sealed <|ctl := Eval rho e; kont := []; mem := s|> []
                     <|ctl := Ret v; kont := []; mem := s'|> ==> fo v ==>
   ?s0 w. srun sealed <|ctl := Eval rho e0; kont := []; mem := s|> []
                      <|ctl := Ret v; kont := []; mem := s0|> /\
          wext (id_world s) w /\ GStore w s0 s') /\
 (!x s'. srun sealed <|ctl := Eval rho e; kont := []; mem := s|> []
                     <|ctl := Throw x; kont := []; mem := s'|> ==>
   ?s0 w. srun sealed <|ctl := Eval rho e0; kont := []; mem := s|> []
                      <|ctl := Throw x; kont := []; mem := s0|> /\
          wext (id_world s) w /\ GStore w s0 s')
End

Definition srun_nil_Sstar_statement_def:
 srun_nil_Sstar_statement sealed <=>
 !c c'. srun sealed c [] c' <=> Sstar sealed c c'
End

Inductive EndsSrc:
 (!sealed E pt s c m1 v v' m2 s0 w.
   Sstar sealed c <|ctl := Ret v; kont := []; mem := s0|> /\
   wext (id_world s) w /\ GStore w s0 s /\
   buriJitRun$next E pt m1 = buriJitMachine$MFinal (FReturn v') m2 /\ VR v v' ==>
   EndsSrc sealed E pt s c m1) /\
 (!sealed E pt s c m1 x l msg tv m2 s0 w.
   Sstar sealed c <|ctl := Throw x; kont := []; mem := s0|> /\
   wext (id_world s) w /\ GStore w s0 s /\
   buriJitRun$next E pt m1 = buriJitMachine$MFinal (FError (buriJitMachine$VExn l)) m2 /\
   tget l m2.m_heap = SOME (OExn msg tv) /\ exn_ok x msg ==>
   EndsSrc sealed E pt s c m1)
End

Definition call_preservation_src_statement_def:
 call_preservation_src_statement sealed D E pt <=>
 !s m c ps body0 b1 e args n.
   D_wf sealed D ==> KRef sealed D ps body0 b1 ==> KRef sealed D ps b1 e ==>
   StoreHas D s ==> store_ok s ==>
   Com s m ==> CompFn c ps e ==> LENGTH ps = LENGTH args ==> entered m c args ==>
   let c0 = <|ctl := Eval (ZIP (ps,args)) body0; kont := []; mem := s|> in
   let ce = <|ctl := Eval (ZIP (ps,args)) e; kont := []; mem := s|> in
   (?c' m' k. Sstar sealed ce c' /\ TN E pt k m m' /\ n <= k /\ MS s c' m') \/
   (?m1. EndsSrc sealed E pt s c0 m1 /\ TStar E pt m m1)
End

Definition fv_def:
 (fv (EVar x) = [x]) /\
 (fv (ELam x b) = FILTER (\y. ~buriKLSyntax$text_eqb y x) (fv b)) /\
 (fv (ELet x a b) = fv a ++ FILTER (\y. ~buriKLSyntax$text_eqb y x) (fv b)) /\
 (fv (EIf c a b) = fv c ++ fv a ++ fv b) /\
 (fv (EAnd a b) = fv a ++ fv b) /\
 (fv (EOr a b) = fv a ++ fv b) /\
 (fv (ETrap a b) = fv a ++ fv b) /\
 (fv (ECond cl) = fv_clauses cl) /\
 (fv (EFreeze b) = fv b) /\
 (fv (EType b) = fv b) /\
 (fv (EDefun _ _ _) = []) /\
 (fv (EApp h args) = fv h ++ fv_args args) /\
 (fv (ECall _ args) = fv_args args) /\
 (fv (ENum _) = []) /\ (fv (EStr _) = []) /\ (fv (ESym _) = []) /\
 (fv (EBool _) = []) /\ (fv ENil = []) /\
 (fv_clauses [] = []) /\
 (fv_clauses ((c,b)::rest) = fv c ++ fv b ++ fv_clauses rest) /\
 (fv_args [] = []) /\
 (fv_args (a::rest) = fv a ++ fv_args rest)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition fund_below_def:
 fund_below sealed D k <=>
 !j. j < k ==> !w g rho0 rho e.
   wf_world w ==> EnvRel_with (VRel sealed D j) w g rho0 rho ==>
   (!x. MEM x (fv e) ==> MEM x g \/ (lookup x rho0 = NONE /\ lookup x rho = NONE)) ==>
   ERel sealed D j w rho0 e rho e
End

Definition fund_gen_statement_def:
 fund_gen_statement sealed D <=> D_wf sealed D ==> !k. fund_below sealed D (SUC k)
End

Definition PoutRel_def:
 PoutRel sealed D k w out0 out = case out0,out of
   ORet v0 s0,ORet v s => (?w'. wext w w' /\ VRel sealed D k w' v0 v /\ SRel sealed D k w' s0 s)
 | OThrow x0,OThrow x => (x0 = x)
 | OWrong _,OWrong _ => T
 | OEval e0,OEval e => (e0 = e)
 | OFail r0,OFail r => (r0 = r)
 | _,_ => F
End

Definition PrimOutRel_def:
 PrimOutRel sealed D k w p0 p = case p0,p of
   PDone out0,PDone out => PoutRel sealed D k w out0 out
 | PIO q0 c0,PIO q c => (q0 = q /\ !r. PoutRel sealed D k w (c0 r) (c r))
 | _,_ => F
End

Definition prim_compat_statement_def:
 prim_compat_statement sealed D <=> !k w.
   (!p args0 args s0 s.
     LIST_REL (VRel sealed D k w) args0 args ==> SRel sealed D k w s0 s ==>
     PrimOutRel sealed D k w (prim_rule_r (jit_rules sealed) jit_profile p args0 s0)
                             (prim_rule_r (jit_rules sealed) jit_profile p args s)) /\
   (!g n rule args0 args s0 s.
     (jit_rules sealed).port_prim g = SOME (n,rule) ==>
     LIST_REL (VRel sealed D k w) args0 args ==> SRel sealed D k w s0 s ==>
     PrimOutRel sealed D k w (rule jit_profile args0 s0) (rule jit_profile args s))
End

val _ = export_theory();
