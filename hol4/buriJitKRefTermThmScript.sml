open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitLowerRelTheory buriJitKTermTheory buriJitKTermBaseTheory buriJitKRefTermTheory;
val _ = new_theory "buriJitKRefTermThm";
val _ = numLib.prefer_num();

Definition atom_in_def:
 atom_in g a = case a of
   EVar y => buriKLParse$bound g y
 | _ => IS_SOME (buriJitLowerRel$lit_val a)
End

val goals = [
("KTerm_refl", ``!sealed D g e. buriJitKTerm$D_wf sealed D ==>
    buriJitKTerm$scoped g e = T ==> KTerm sealed D g e e``),
 ("KTerm_fundamental", ``!sealed D k w rho rho0 e.
    buriJitKTerm$D_wf sealed D ==> buriJitKTerm$wf_world w ==>
    buriJitKTerm$EnvRelAll sealed D k w rho rho0 ==>
    buriJitKTerm$ERel sealed D k w rho e rho0 e``),
 ("Forall2_flip", ``!(Q:'a -> 'b -> bool) l1 l2.
    LIST_REL Q l1 l2 ==> LIST_REL (\b a. Q a b) l2 l1``),
 ("KTerm_compat_lit", ``!sealed D g e v.
    buriJitLowerRel$lit_val e = SOME v ==> KTerm sealed D g e e``),
 ("KTerm_compat_var", ``!sealed D g x.
    MEM x g ==> KTerm sealed D g (EVar x) (EVar x)``),
 ("KTerm_compat_let", ``!sealed D g x a0 a b0 b.
    KTerm sealed D g a0 a ==> KTerm sealed D (x::g) b0 b ==>
    KTerm sealed D g (ELet x a0 b0) (ELet x a b)``),
 ("KTerm_compat_if", ``!sealed D g c0 c a0 a b0 b.
    KTerm sealed D g c0 c ==> KTerm sealed D g a0 a ==> KTerm sealed D g b0 b ==>
    KTerm sealed D g (EIf c0 a0 b0) (EIf c a b)``),
 ("KTerm_compat_and", ``!sealed D g a0 a b0 b.
    KTerm sealed D g a0 a ==> KTerm sealed D g b0 b ==>
    KTerm sealed D g (EAnd a0 b0) (EAnd a b)``),
("KTerm_compat_or", ``!sealed D g a0 a b0 b.
    KTerm sealed D g a0 a ==> KTerm sealed D g b0 b ==>
    KTerm sealed D g (EOr a0 b0) (EOr a b)``),
 ("KTerm_compat_cond", ``!sealed D g cl0 cl.
    LIST_REL (\p0 p. KTerm sealed D g (FST p0) (FST p) /\
                    KTerm sealed D g (SND p0) (SND p)) cl0 cl ==>
    KTerm sealed D g (ECond cl0) (ECond cl)``),
 ("KTerm_compat_type", ``!sealed D g a0 a.
    KTerm sealed D g a0 a ==> KTerm sealed D g (EType a0) (EType a)``),
 ("KTerm_compat_trap", ``!sealed D g a0 a h0 h.
    buriJitKTerm$D_wf sealed D ==> KTerm sealed D g a0 a ==> KTerm sealed D g h0 h ==>
    KTerm sealed D g (ETrap a0 h0) (ETrap a h)``),
 ("KTerm_compat_lambda", ``!sealed D g x b0 b.
    KTerm sealed D (x::g) b0 b ==> KTerm sealed D g (ELam x b0) (ELam x b)``),
 ("KTerm_compat_freeze", ``!sealed D g b0 b.
    KTerm sealed D g b0 b ==> KTerm sealed D g (EFreeze b0) (EFreeze b)``),
 ("KTerm_compat_call", ``!sealed D g f as0 as1.
    buriJitKTerm$D_wf sealed D ==> LIST_REL (KTerm sealed D g) as0 as1 ==>
    KTerm sealed D g (ECall f as0) (ECall f as1)``),
 ("KTerm_compat_app", ``!sealed D g h0 h as0 as1.
    buriJitKTerm$D_wf sealed D ==> KTerm sealed D g h0 h ==>
    LIST_REL (KTerm sealed D g) as0 as1 ==>
    KTerm sealed D g (EApp h0 as0) (EApp h as1)``),
("KTerm_compat_defun", ``!sealed D g f ps b. buriJitKTerm$D_wf sealed D ==>
   KTerm sealed D g (EDefun f ps b) (EDefun f ps b)``),
 ("KTerm_adequacy", ``!sealed D g e0 e rho s.
   buriJitKTerm$D_wf sealed D ==> KTerm sealed D g e0 e ==>
   EVERY (\p. buriJitKTerm$fo (SND p)) rho ==>
   (!x. MEM x g ==> ?v. buriKLValue$lookup x rho = SOME v) ==>
   buriJitKTerm$StoreHas D s ==> store_ok s ==>
   (!v s0. buriJitKTerm$srun sealed <|ctl := Eval rho e0; kont := []; mem := s|> []
             <|ctl := Ret v; kont := []; mem := s0|> ==> buriJitKTerm$fo v ==>
     ?s' w. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := []; mem := s|> []
             <|ctl := Ret v; kont := []; mem := s'|> /\
            buriJitKTerm$wext (buriJitKTerm$id_world s) w /\ buriJitKTerm$GStore w s' s0) /\
   (!x s0. buriJitKTerm$srun sealed <|ctl := Eval rho e0; kont := []; mem := s|> []
             <|ctl := Throw x; kont := []; mem := s0|> ==>
     ?s' w. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := []; mem := s|> []
             <|ctl := Throw x; kont := []; mem := s'|> /\
            buriJitKTerm$wext (buriJitKTerm$id_world s) w /\ buriJitKTerm$GStore w s' s0)``),
 ("KTerm_diverges", ``!sealed D g e0 e rho s.
   buriJitKTerm$D_wf sealed D ==> KTerm sealed D g e0 e ==>
   EVERY (\p. buriJitKTerm$fo (SND p)) rho ==>
   (!x. MEM x g ==> ?v. buriKLValue$lookup x rho = SOME v) ==>
   buriJitKTerm$StoreHas D s ==> store_ok s ==>
   (!c'. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := []; mem := s|> [] c' ==>
     !v s'. c' <> <|ctl := Ret v; kont := []; mem := s'|> /\
       (!x. c' <> <|ctl := Throw x; kont := []; mem := s'|>)) ==>
   (!v s0. buriJitKTerm$fo v ==>
      ~buriJitKTerm$srun sealed <|ctl := Eval rho e0; kont := []; mem := s|> []
         <|ctl := Ret v; kont := []; mem := s0|>) /\
   (!x s0. ~buriJitKTerm$srun sealed <|ctl := Eval rho e0; kont := []; mem := s|> []
         <|ctl := Throw x; kont := []; mem := s0|>)``),
 ("KTerm_compose", ``!sealed D. KTerm_compose_statement sealed D``),
 ("ObsT_red1", ``!sealed k w c0 c c1.
   next_r (buriJitKTerm$jit_rules_nr sealed) jit_profile c = MTau c1 ==>
   buriJitKTerm$ObsT sealed k w c0 c1 ==> buriJitKTerm$ObsT sealed k w c0 c``),
 ("ObsT_red", ``!sealed k w c0 c c1.
   buriJitKTerm$srun sealed c [] c1 ==>
   buriJitKTerm$ObsT sealed k w c0 c1 ==> buriJitKTerm$ObsT sealed k w c0 c``),
 ("ERel_red", ``!sealed D k w rho0 e0 rho e.
   (!j w' ks s0 s. j <= k ==> buriJitKTerm$wext w w' ==>
     buriJitKTerm$SRel sealed D j w' s0 s ==>
     ?rho' e' s'. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := ks; mem := s|> []
                   <|ctl := Eval rho' e'; kont := ks; mem := s'|> /\
       buriJitKTerm$SRel sealed D j w' s0 s' /\ buriJitKTerm$ERel sealed D j w' rho0 e0 rho' e') ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho e``),
 ("ERel_red_same", ``!sealed D k w rho0 e0 rho e rho' e'.
   (!ks s. buriJitKTerm$srun sealed <|ctl := Eval rho e; kont := ks; mem := s|> []
             <|ctl := Eval rho' e'; kont := ks; mem := s|>) ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho' e' ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho e``),
("srun_tau", “!sealed c c' t c''.
   next_r (jit_rules_nr sealed) jit_profile c = MTau c' ==>
   buriJitKTerm$srun sealed c' t c'' ==> buriJitKTerm$srun sealed c t c''”),
 ("srun_refl", “!sealed c. buriJitKTerm$srun sealed c [] c”),
 ("sval_next", “!sealed rho a v kont0 s.
   buriJitKTermBase$sval rho a = SOME v ==>
   next_r (jit_rules_nr sealed) jit_profile
     <|ctl := Eval rho a; kont := kont0; mem := s|> =
   MTau <|ctl := Ret v; kont := kont0; mem := s|>”),
 ("ERel_red_let", “!sealed D k w rho0 e0 x a b v rho.
   buriJitKTermBase$sval rho a = SOME v ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 ((x,v)::rho) b ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (ELet x a b)”),
 ("ERel_red_if", “!sealed D k w rho0 e0 c a b bv rho.
   buriJitKTermBase$sval rho c = SOME (VBool bv) ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (if bv then a else b) ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (EIf c a b)”),
 ("ERel_red_cond", “!sealed D k w rho0 e0 c b rest bv rho.
   buriJitKTermBase$sval rho c = SOME (VBool bv) ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (if bv then b else ECond rest) ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (ECond ((c,b)::rest))”),
 ("ERel_red_type", “!sealed D k w rho0 e0 a rho.
   buriJitKTerm$ERel sealed D k w rho0 e0 rho a ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (EType a)”),
 ("ERel_red_call", “!sealed D k w rho0 e0 f ps b args vs rho.
   MEM (f,FUser ps b) D ==>
   LIST_REL (\a u. buriJitKTermBase$sval rho a = SOME u) args vs ==>
   LENGTH vs = LENGTH ps ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 (ZIP (ps,vs)) b ==>
   buriJitKTerm$ERel sealed D k w rho0 e0 rho (ECall f args)”),
("SRel_with_cell_r", “!sealed D k w s0 s.
    buriJitKTerm$SRel sealed D k w s0 s ==>
    buriJitKTerm$SRel sealed D k w s0 (buriKLPort$with_cell s)”),
 ("ERel_red_app_lam", “!sealed D k w rho0 e0 x b a v rho.
    buriJitKTermBase$sval rho a = SOME v ==>
    (!l. buriJitKTerm$ERel sealed D k w rho0 e0
           ((x,v)::(buriKLPort$id_key,VVec l)::rho) b) ==>
    buriJitKTerm$ERel sealed D k w rho0 e0 rho (EApp (ELam x b) [a])”),
 ("atom_rel", “!sealed D k w g rho0 rho a.
    buriJitKTerm$EnvRel_with (buriJitKTerm$VRel sealed D k) w g rho0 rho ==>
    atom_in g a ==>
    ?v0 v. buriJitKTermBase$sval rho0 a = SOME v0 /\
           buriJitKTermBase$sval rho a = SOME v /\
           buriJitKTerm$VRel sealed D k w v0 v”),
 ("KTerm_lambda_app", “!sealed D g x a b0 b.
    atom_in g a ==> ~MEM buriKLPort$id_key g ==>
    buriJitKRefTerm$KTerm sealed D (x::g) b0 b ==>
    buriJitKRefTerm$KTerm sealed D g (EApp (ELam x b0) [a]) (ELet x a b)”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "Forall2_flip" then 2 else 0)
 then print ("BURI_GOAL JitKRefTermThm.JitKRefTermThm." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKRefTermThm.JitKRefTermThm." goals;
val _ = export_theory();
