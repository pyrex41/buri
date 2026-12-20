open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     pairTheory optionTheory stringTheory buriObservationTheory
     buriJitBytecodeTheory buriJitMachineTheory buriJitLoaderTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLParseTheory buriKLPortTheory
     buriJitLowerRelTheory buriJitLowerCheckTheory buriJitLowerStepTheory
     buriJitLowerStage0Theory buriJitNormTheory buriJitNormStage0Theory
     buriJitFrontDTheory buriJitProfileTheory buriJitKRefTheory buriJitKRefBaseTheory;
val _ = new_theory "buriJitFrontSugar";
val _ = numLib.prefer_num();


Definition thaw_name_def:
 thaw_name = buriJitFrontD$thaw_name
End

Definition protect_name_def:
 protect_name = buriJitFrontD$protect_name
End

Definition all2_def:
 (all2 (f:'a -> 'b -> bool) [] ys = NULL ys) /\
 (all2 f (a::xs) ys =
    case ys of [] => F | b::bs => f a b /\ all2 f xs bs)
End

Definition num_eqb'_def:
 num_eqb' a b =
   case (a,b) of
     (NInt x,NInt y) => x = y
   | (NFloat x,NFloat y) => x = y
   | _ => F
End

Definition lit_eqb_def:
 lit_eqb e0 e =
   case (e0,e) of
     (ENum a,ENum b) => num_eqb' a b
   | (EStr a,EStr b) => text_eqb a b
   | (ESym a,ESym b) => text_eqb a b
   | (EBool a,EBool b) => a = b
   | (ENil,ENil) => T
   | _ => F
End

Definition is_true_lit_def:
 is_true_lit e = case e of EBool T => T | _ => F
End

val _ = type_abbrev ("Chk", ``:num list list -> expr -> expr -> bool``);

Definition sugar_type_statement_def:
 sugar_type_statement sealed D <=>
   !g a0 e. KRef sealed D g a0 e ==> KRef sealed D g (EType a0) e
End

Definition sugar_protect_statement_def:
 sugar_protect_statement sealed D <=>
   !g a0 e. buriJitFrontD$D_has_kernel_protect D ==> KRef sealed D g a0 e ==>
     KRef sealed D g (ECall protect_name [a0]) e
End

Definition sugar_lamapp_statement_def:
 sugar_lamapp_statement sealed D <=>
   !g x a0 a b0 b. ~MEM id_key g ==> KRef sealed D g a0 a ==>
     KRef sealed D (x::g) b0 b ==>
     KRef sealed D g (EApp (ELam x b0) [a0]) (ELet x a b)
End

Definition cond_true_statement_def:
 cond_true_statement sealed D <=>
   !g b0 rest0 e. KRef sealed D g b0 e ==>
     KRef sealed D g (ECond ((EBool T,b0)::rest0)) e
End

Definition cond_if_statement_def:
 cond_if_statement sealed D <=>
   !g c0 c b0 b rest0 r. KRef sealed D g c0 c ==> KRef sealed D g b0 b ==>
     KRef sealed D g (ECond rest0) r ==>
     KRef sealed D g (ECond ((c0,b0)::rest0)) (EIf c b r)
End

Definition thaw_sugar_statement_def:
 thaw_sugar_statement sealed D <=>
   !g a0 a. D_wf sealed D ==> buriJitFrontD$D_has_kernel_thaw D ==>
     KRef sealed D g a0 a ==> KRef sealed D g (ECall thaw_name [a0]) (EApp a [])
End

Definition trap_sugar_statement_def:
 trap_sugar_statement sealed D <=>
   !g a0 a h0 h x. D_wf sealed D ==> ~MEM x g ==> ~MEM id_key g ==>
     KRef sealed D g a0 a ==> KRef sealed D g h0 h ==>
     KRef sealed D g (ETrap a0 h0) (ETrap a (ELam x (EApp h [EVar x])))
End

Definition chk_cong_def:
 chk_cong check g e0 e <=>
 lit_eqb e0 e \/
 (case (e0,e) of
    (EVar x,EVar y) => buriKLSyntax$text_eqb x y /\ buriKLParse$bound g x
  | (ELet x a0 b0,ELet y a b) => buriKLSyntax$text_eqb x y /\ check g a0 a /\ check (x::g) b0 b
  | (EIf c0 a0 b0,EIf c a b) => check g c0 c /\ check g a0 a /\ check g b0 b
  | (EAnd a0 b0,EAnd a b) => check g a0 a /\ check g b0 b
  | (EOr a0 b0,EOr a b) => check g a0 a /\ check g b0 b
  | (ECond cl0,ECond cl) => all2 (\p0 p. check g (FST p0) (FST p) /\ check g (SND p0) (SND p)) cl0 cl
  | (EType a0,EType a) => check g a0 a
  | (ETrap a0 h0,ETrap a h) => check g a0 a /\ check g h0 h
  | (ELam x b0,ELam y b) => buriKLSyntax$text_eqb x y /\ check (x::g) b0 b
  | (EFreeze b0,EFreeze b) => check g b0 b
  | (ECall f xs,ECall f' ys) => buriKLSyntax$text_eqb f f' /\ all2 (check g) xs ys
  | (EApp h0 xs,EApp h ys) => check g h0 h /\ all2 (check g) xs ys
  | _ => F)
End

Definition chk_cond_def:
 chk_cond check (g:num list list) e0 e =
 case e0 of
    ECond ((c0,b0)::rest0) =>
      (is_true_lit c0 /\ check g b0 e) \/
      (case e of EIf c b r => check g c0 c /\ check g b0 b /\ check g (ECond rest0) r
               | _ => F)
  | _ => F
End

Definition has_protect_def:
 has_protect D =
 case buriKLValue$lookup protect_name D of
    SOME (FUser [p] (EVar q)) => buriKLSyntax$text_eqb p q
  | _ => F
End

Definition has_thaw_def:
 has_thaw D =
 case buriKLValue$lookup thaw_name D of
    SOME (FUser [p] (EApp (EVar q) [])) => buriKLSyntax$text_eqb p q
  | _ => F
End

Definition chk_sugar_def:
 chk_sugar D check g e0 e =
 case e0 of
    EType a0 => check g a0 e
  | ECall f [a0] => buriKLSyntax$text_eqb f protect_name /\ has_protect D /\ check g a0 e
  | EApp (ELam x b0) [a0] =>
      ~buriKLParse$bound g buriKLPort$id_key /\
      (case e of ELet y a b => buriKLSyntax$text_eqb x y /\ check g a0 a /\ check (x::g) b0 b
               | _ => F)
  | _ => F
End

Definition chk_thaw_def:
 chk_thaw D check (g:num list list) e0 e =
 case (e0,e) of
    (ECall f [a0],EApp a []) => buriKLSyntax$text_eqb f thaw_name /\ has_thaw D /\ check g a0 a
  | _ => F
End

Definition chk_trap_def:
 chk_trap check g e0 e =
 case (e0,e) of
    (ETrap a0 h0,ETrap a (ELam x (EApp h [EVar y]))) =>
      buriKLSyntax$text_eqb x y /\ ~buriKLParse$bound g x /\
      ~buriKLParse$bound g buriKLPort$id_key /\ check g a0 a /\ check g h0 h
  | _ => F
End

Definition chk_front_def:
 (chk_front D 0 = (\g e0 e. F)) /\
 (chk_front D (SUC n) =
   (\g e0 e. chk_cong (chk_front D n) g e0 e \/
             chk_cond (chk_front D n) g e0 e \/
             chk_sugar D (chk_front D n) g e0 e \/
             chk_thaw D (chk_front D n) g e0 e \/
             chk_trap (chk_front D n) g e0 e))
End

Definition RecSound_def:
 RecSound sealed D check =
   !g a b. check g a b ==> buriJitKRef$KRef sealed D g a b
End

Definition nm_def:
 nm s = buriKLSyntax$of_string s
End

Definition Dk_def:
 Dk = [(protect_name,FUser [buriJitFrontSugar$nm "V"] (EVar (buriJitFrontSugar$nm "V")));
       (thaw_name,FUser [buriJitFrontSugar$nm "V"] (EApp (EVar (buriJitFrontSugar$nm "V")) []))]
End

Definition front_row_def:
 front_row rows r =
   case buriJitFrontD$D_of rows r.r_name of
     SOME D =>
       chk_front D (SUC (buriJitFrontD$dsize r.r_src + buriJitFrontD$dsize r.r_low))
                 r.r_params r.r_src r.r_low
   | NONE => F
End

Definition front_report_def:
 front_report rows =
   let acc = FILTER (front_row rows) rows in
     ((LENGTH rows,LENGTH acc),MAP (\r. buriJitNormStage0$show r.r_name) acc)
End

val goals = [
("all2_Forall2", “!f Q : 'a -> 'b -> bool.
   (!a b. f a b = T ==> Q a b) ==>
   !l0 l. all2 f l0 l = T ==> LIST_REL Q l0 l”),
 ("lookup_In_gen", “!x l (v : 'a). buriKLValue$lookup x l = SOME v ==> MEM (x,v) l”),
 ("bound_true", “!g x. buriKLParse$bound g x = T ==> MEM x g”),
 ("bound_false", “!g x. buriKLParse$bound g x = F ==> ~MEM x g”),
 ("lit_eqb_spec", “!e0 e. lit_eqb e0 e = T ==>
   e0 = e /\ ?v. buriJitLowerRel$lit_val e0 = SOME v”),
 ("is_true_lit_eq", “!e. is_true_lit e = T ==> e = EBool T”),
 ("fb_all", “!sealed D. buriJitKRef$D_wf sealed D ==>
   !k. buriJitKRef$fund_below sealed D k”),
 ("appall", “!sealed D. buriJitKRef$D_wf sealed D ==>
   !k w K0 K. buriJitKRef$KRel sealed D k w K0 K ==>
   buriJitKRefBase$AppAll sealed D k w K0 K”),
("EnvRel_skip_src", ``!sealed D j w g rho0 rho y u.
   EnvRel_with (VRel sealed D j) w g rho0 rho ==> ~MEM y g ==>
   EnvRel_with (VRel sealed D j) w g ((y,u)::rho0) rho``),
 ("EnvRel_skip_tgt", ``!sealed D j w g rho0 rho y u.
   EnvRel_with (VRel sealed D j) w g rho0 rho ==> ~MEM y g ==>
   EnvRel_with (VRel sealed D j) w g rho0 ((y,u)::rho)``),
 ("SRel_with_cell_r", ``!sealed D k w s0 s.
   SRel sealed D k w s0 s ==> SRel sealed D k w s0 (with_cell s)``),
 ("ERel_push_src", ``!sealed D k w rho0 e0 rho e e0' rho' e' F0 st0 push.
   (!K0 s0. srun sealed <|ctl := Eval rho0 e0; kont := K0; mem := s0|> []
     <|ctl := Eval rho0 e0'; kont := F0 K0 s0; mem := st0 s0|>) ==>
   (!K s. next_r (jit_rules sealed) jit_profile <|ctl := Eval rho e; kont := K; mem := s|> =
     MTau <|ctl := Eval rho' e'; kont := push K; mem := s|>) ==>
   (!j w' s0 s. SRel sealed D j w' s0 s ==> SRel sealed D j w' (st0 s0) s) ==>
   (!j w' K0 K s0. j < k ==> wext w w' ==> KRel sealed D j w' K0 K ==>
     KRel sealed D j w' (F0 K0 s0) (push K)) ==>
   (!j w'. j < k ==> wext w w' ==> ERel sealed D j w' rho0 e0' rho' e') ==>
   ERel sealed D k w rho0 e0 rho e``),
 ("sugar_type", ``!sealed D. sugar_type_statement sealed D``),
 ("cond_true", ``!sealed D. cond_true_statement sealed D``),
 ("KRel_KCond_KIf", ``!sealed D k w b0 rest0 rho0 b r rho K0 K.
   KRel sealed D k w K0 K ==> ERel sealed D k w rho0 b0 rho b ==>
   ERel sealed D k w rho0 (ECond rest0) rho r ==>
   KRel sealed D k w (KCond b0 rest0 rho0::K0) (KIf b r rho::K)``),
 ("cond_if", ``!sealed D. cond_if_statement sealed D``),
("KRel_protect", “!sealed D k w p rho0 ks0 ks.
   MEM (protect_name,FUser [p] (EVar p)) D ==>
   buriJitKRef$KRel sealed D k w ks0 ks ==>
   buriJitKRef$KRel sealed D k w (KCallArgs protect_name [] [] rho0::ks0) ks”),
 ("sugar_protect", “!sealed D. sugar_protect_statement sealed D”),
 ("KRel_lamapp", “!sealed D k w x b0 rho0' b rho ks0 ks.
   buriJitKRef$KRel sealed D k w ks0 ks ==>
   (!j w' v0 v. j <= k ==> buriJitKRef$wext w w' ==>
     buriJitKRef$VRel sealed D j w' v0 v ==>
     buriJitKRef$ERel sealed D j w' ((x,v0)::rho0') b0 ((x,v)::rho) b) ==>
   !rho0. buriJitKRef$KRel sealed D k w
     (KArgs (buriKLValue$VLam x b0 rho0') [] [] rho0::ks0) (KLet x b rho::ks)”),
 ("sugar_lamapp", “!sealed D. sugar_lamapp_statement sealed D”),
 ("KRel_thaw", “!sealed D k w v rho0 rho ks0 ks.
   MEM (thaw_name,FUser [v] (EApp (EVar v) [])) D ==>
   buriJitKRef$KRel sealed D k w ks0 ks ==>
   buriJitKRefBase$AppAll sealed D k w ks0 ks ==>
   buriJitKRef$KRel sealed D k w (KCallArgs thaw_name [] [] rho0::ks0) (KHead [] rho::ks)”),
 ("thaw_sugar", “!sealed D. thaw_sugar_statement sealed D”),
 ("next_lam", “!sealed rho x b ks s.
   next_r (jit_rules sealed) jit_profile <|ctl := Eval rho (ELam x b); kont := ks; mem := s|> =
   MTau <|ctl := Ret (buriKLValue$VLam x b (tagged_env rho s)); kont := ks; mem := with_cell s|>”),
 ("next_ret_lam_exn", “!sealed x b rho' y ks s.
   next_r (jit_rules sealed) jit_profile
     <|ctl := Ret (buriKLValue$VLam x b rho'); kont := KApply [buriKLValue$VExn y]::ks; mem := s|> =
   MTau <|ctl := Eval ((x,buriKLValue$VExn y)::rho') b; kont := ks; mem := s|>”),
("next_app", “!sealed rho h args K s.
   next_r (jit_rules sealed) jit_profile <|ctl := Eval rho (EApp h args); kont := K; mem := s|> =
   MTau <|ctl := Eval rho h; kont := KHead args rho::K; mem := s|>”),
 ("VRel_exn", “!sealed D k w x.
   buriJitKRef$VRel sealed D k w (VExn x) (VExn x)”),
 ("KRel_apply_head", “!sealed D k w x e env' K0 K.
   buriJitKRef$KRel sealed D k w K0 K ==>
   buriJitKRefBase$AppAll sealed D k w K0 K ==>
   buriKLValue$lookup e env' = SOME (VExn x) ==>
   buriJitKRef$KRel sealed D k w (KApply [VExn x]::K0) (KHead [EVar e] env'::K)”),
 ("trap_eta_handler", “!sealed D j w h0 rho0 e h rho K0 K x s0 s.
   buriJitKRef$KRel sealed D j w K0 K ==>
   buriJitKRefBase$AppAll sealed D j w K0 K ==>
   buriJitKRef$SRel sealed D j w s0 s ==>
   (!i w' l. i <= j ==> buriJitKRef$wext w w' ==>
     buriJitKRef$ERel sealed D i w' rho0 h0 ((e,VExn x)::(id_key,VVec l)::rho) h) ==>
   buriJitKRef$ObsT sealed j w
     <|ctl := Eval rho0 h0; kont := KApply [VExn x]::K0; mem := s0|>
     <|ctl := Eval rho (ELam e (EApp h [EVar e])); kont := KApply [VExn x]::K; mem := s|>”),
 ("KRel_trap_eta", “!sealed D k w h0 rho0 e h rho K0 K.
   buriJitKRef$KRel sealed D k w K0 K ==>
   buriJitKRefBase$AppAll sealed D k w K0 K ==>
   (!j w' l x. j <= k ==> buriJitKRef$wext w w' ==>
     buriJitKRef$ERel sealed D j w' rho0 h0 ((e,VExn x)::(id_key,VVec l)::rho) h) ==>
   buriJitKRef$KRel sealed D k w (KTrap h0 rho0::K0) (KTrap (ELam e (EApp h [EVar e])) rho::K)”),
 ("trap_sugar", “!sealed D. trap_sugar_statement sealed D”),
 ("has_protect_In", “!D. has_protect D = T ==>
   ?p. MEM (protect_name,FUser [p] (EVar p)) D”),
 ("has_thaw_In", “!D. has_thaw D = T ==>
   ?p. MEM (thaw_name,FUser [p] (EApp (EVar p) [])) D”),
("chk_cond_sound", “!sealed D.
    !rec. RecSound sealed D rec ==> !g e0 e.
    chk_cond rec g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_sugar_sound", “!sealed D.
    !rec. RecSound sealed D rec ==> !g e0 e.
    chk_sugar D rec g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_thaw_sound", “!sealed D.
    buriJitKRef$D_wf sealed D ==>
    !rec. RecSound sealed D rec ==> !g e0 e.
    chk_thaw D rec g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_trap_sound", “!sealed D.
    buriJitKRef$D_wf sealed D ==>
    !rec. RecSound sealed D rec ==> !g e0 e.
    chk_trap rec g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_cong_sound_h", “!sealed D.
    buriJitKRef$D_wf sealed D ==>
    buriJitKRef$compat_lit_statement sealed D ==>
    buriJitKRef$compat_var_statement sealed D ==>
    buriJitKRef$compat_let_statement sealed D ==>
    buriJitKRef$compat_if_statement sealed D ==>
    buriJitKRef$compat_and_statement sealed D ==>
    buriJitKRef$compat_or_statement sealed D ==>
    buriJitKRef$compat_cond_statement sealed D ==>
    buriJitKRef$compat_type_statement sealed D ==>
    buriJitKRef$compat_trap_statement sealed D ==>
    buriJitKRef$compat_lambda_statement sealed D ==>
    buriJitKRef$compat_freeze_statement sealed D ==>
    buriJitKRef$compat_call_statement sealed D ==>
    buriJitKRef$compat_app_statement sealed D ==>
    !rec. RecSound sealed D rec ==> !g e0 e.
    chk_cong rec g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_front_sound_h", “!sealed D.
    buriJitKRef$D_wf sealed D ==>
    buriJitKRef$compat_lit_statement sealed D ==>
    buriJitKRef$compat_var_statement sealed D ==>
    buriJitKRef$compat_let_statement sealed D ==>
    buriJitKRef$compat_if_statement sealed D ==>
    buriJitKRef$compat_and_statement sealed D ==>
    buriJitKRef$compat_or_statement sealed D ==>
    buriJitKRef$compat_cond_statement sealed D ==>
    buriJitKRef$compat_type_statement sealed D ==>
    buriJitKRef$compat_trap_statement sealed D ==>
    buriJitKRef$compat_lambda_statement sealed D ==>
    buriJitKRef$compat_freeze_statement sealed D ==>
    buriJitKRef$compat_call_statement sealed D ==>
    buriJitKRef$compat_app_statement sealed D ==>
    !n g e0 e.
    chk_front D n g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_cong_sound", “!sealed D.
    buriJitKRef$D_wf sealed D ==>
    !rec. RecSound sealed D rec ==> !g e0 e.
    chk_cong rec g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
 ("chk_front_sound", “!sealed D.
    buriJitKRef$D_wf sealed D ==>
    !n g e0 e.
    chk_front D n g e0 e = T ==> buriJitKRef$KRef sealed D g e0 e”),
("cond_chain_accepted", “chk_front Dk 10 [nm "C"] (ECond [(EVar (nm "C"), ENum (NInt 1)); (EBool T, ENum (NInt 2))])
   (EIf (EVar (nm "C")) (ENum (NInt 1)) (ENum (NInt 2))) = T”),
 ("cond_chain_swapped_rejected", “chk_front Dk 10 [nm "C"] (ECond [(EVar (nm "C"), ENum (NInt 1)); (EBool T, ENum (NInt 2))])
   (EIf (EVar (nm "C")) (ENum (NInt 2)) (ENum (NInt 1))) = F”),
 ("cond_raise_accepted", “chk_front Dk 10 [nm "C"] (ECond [(EVar (nm "C"), ENum (NInt 1))]) (EIf (EVar (nm "C")) (ENum (NInt 1)) (ECond [])) = T”),
 ("protect_type_accepted", “chk_front Dk 10 [nm "X"] (ECall protect_name [EType (EVar (nm "X"))]) (EVar (nm "X")) = T”),
 ("protect_without_D_rejected", “chk_front [] 10 [nm "X"] (ECall protect_name [EVar (nm "X")]) (EVar (nm "X")) = F”),
 ("thaw_accepted", “chk_front Dk 10 [nm "X"] (ECall thaw_name [EVar (nm "X")]) (EApp (EVar (nm "X")) []) = T”),
 ("lamapp_accepted", “chk_front Dk 10 [] (EApp (ELam (nm "Y") (EVar (nm "Y"))) [ENum (NInt 1)]) (ELet (nm "Y") (ENum (NInt 1)) (EVar (nm "Y"))) = T”),
 ("lamapp_two_rejected", “chk_front Dk 10 [nm "M"] (EApp (ELam (nm "Y") (EVar (nm "Y"))) [ENum (NInt 1); EVar (nm "M")])
   (EApp (ELet (nm "Y") (ENum (NInt 1)) (EVar (nm "Y"))) [EVar (nm "M")]) = F”),
("curried_rejected", ``
 chk_front Dk 10 [nm "F"; nm "A"; nm "B"] (EApp (EVar (nm "F")) [EVar (nm "A"); EVar (nm "B")])
   (EApp (EApp (EVar (nm "F")) [EVar (nm "A")]) [EVar (nm "B")]) = F``),
 ("evalkl_rejected", ``
 chk_front Dk 10 [nm "X"] (ECall (nm "eval-kl") [EVar (nm "X")]) (ECall (nm "shen-jit.eval-kl") [EVar (nm "X")]) = F``),
 ("fn_rejected", ``
 chk_front Dk 10 [nm "X"] (EApp (ECall (nm "fn") [ESym (nm "f")]) [EVar (nm "X")]) (ECall (nm "f") [EVar (nm "X")]) = F``),
 ("trap_eta_accepted", ``
 chk_front Dk 10 [nm "X"; nm "H"] (ETrap (EVar (nm "X")) (EVar (nm "H")))
   (ETrap (EVar (nm "X")) (ELam (nm "stage0.lower.exception1") (EApp (EVar (nm "H")) [EVar (nm "stage0.lower.exception1")]))) = T``),
 ("trap_eta_captured_rejected", ``
 chk_front Dk 10 [nm "X"; nm "H"] (ETrap (EVar (nm "X")) (EVar (nm "H")))
   (ETrap (EVar (nm "X")) (ELam (nm "H") (EApp (EVar (nm "H")) [EVar (nm "H")]))) = F``),
 ("trap_lambda_accepted", ``
 chk_front Dk 10 [nm "X"] (ETrap (EVar (nm "X")) (ELam (nm "E") (EVar (nm "E"))))
   (ETrap (EVar (nm "X")) (ELam (nm "E") (EVar (nm "E")))) = T``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "all2_Forall2" then 2 else if id = "lookup_In_gen" then 1 else 0)
 then print ("BURI_GOAL JitFrontSugar.JitFrontSugar." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontSugar.JitFrontSugar." goals;
val _ = export_theory();
