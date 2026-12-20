open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     pairTheory optionTheory stringTheory buriObservationTheory
     buriJitBytecodeTheory buriJitMachineTheory buriJitLoaderTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLParseTheory buriKLPortTheory
     buriJitLowerRelTheory buriJitLowerCheckTheory buriJitLowerStepTheory
     buriJitLowerStage0Theory buriJitNormTheory buriJitNormStage0Theory
     buriJitFrontDTheory buriJitProfileTheory buriJitKRefTheory buriJitKRefBaseTheory;
val _ = new_theory "buriJitFrontInline";
val _ = numLib.prefer_num();


Definition xv_def:
 xv = buriKLParse$kw "x"
End

Definition yv_def:
 yv = buriKLParse$kw "y"
End

Definition lam_cx0_def:
 lam_cx0 = EApp (ELam xv (EVar xv)) [ENum (NInt 1)]
End

Definition lam_cx_def:
 lam_cx = EApp (ELam yv (EVar xv)) [ENum (NInt 1)]
End

Definition let_cx0_def:
 let_cx0 = ELet buriKLPort$id_key (ENum (NInt 1))
                (EApp (EFreeze (EVar buriKLPort$id_key)) [])
End

Definition let_cx_def:
 let_cx = ELet yv (ENum (NInt 1)) (EApp (EFreeze (EVar yv)) [])
End

Definition RnOk_def:
 RnOk rn <=> EVERY (\p. buriJitFrontD$binder_ok (FST p) (SND p)) rn
End

Definition REnv_def:
 REnv sealed defs k w rn g rho0 rho <=>
   !x y. MEM x g ==> buriJitFrontD$var_ok rn x y ==>
     ?v0 v. buriKLValue$lookup x rho0 = SOME v0 /\
            buriKLValue$lookup y rho = SOME v /\
            buriJitKRef$VRel sealed defs k w v0 v
End

Definition aeq_at_def:
 aeq_at sealed defs k <=>
   !w rn g rho0 rho e0 e.
     buriJitKRef$wf_world w ==> REnv sealed defs k w rn g rho0 rho ==>
     RnOk rn ==> buriJitKRef$scoped g e0 ==> buriJitFrontD$aeq rn e0 e ==>
     buriJitKRef$ERel sealed defs k w rho0 e0 rho e
End

Definition aeq_below_def:
 aeq_below sealed defs k <=> !j. j < k ==> aeq_at sealed defs j
End


Definition iter_def:
 (iter sealed 0 c = c) /\
 (iter sealed (SUC n) c =
    let c1 = iter sealed n c in
    case next_r (jit_rules sealed) jit_profile c1 of
      MTau c' => c'
    | _ => c1)
End

Definition is_tau_def:
 is_tau m = case m of MTau _ => T | _ => F
End

Definition is_final_def:
 is_final m = case m of MFinal _ => T | _ => F
End

Definition no_trap_def:
 no_trap k = EVERY (\f. case f of KTrap _ _ => F | _ => T) k
End

Definition not_throw_def:
 not_throw (c:config) = case c.ctl of Throw _ => F | _ => T
End

Definition chain_ok_def:
 chain_ok sealed N c0 <=>
   EVERY (\i. is_tau (next_r (jit_rules sealed) jit_profile (iter sealed i c0)) /\
              no_trap (iter sealed i c0).kont /\ not_throw (iter sealed i c0))
         (GENLIST (\i. i) N) /\
   is_final (next_r (jit_rules sealed) jit_profile (iter sealed N c0)) /\
   no_trap (iter sealed N c0).kont /\ not_throw (iter sealed N c0)
End

Definition Inv_def:
 Inv sealed N c0 c =
   ((?i. i <= N /\ c = iter sealed i c0) \/
    (?x k s. c = <| ctl := Throw x; kont := k; mem := s |> /\
             (?m. x = XUser m) /\ no_trap k))
End

Definition tau_all_def:
 (tau_all sealed 0 c = T) /\
 (tau_all sealed (SUC n) c =
    case next_r (jit_rules sealed) jit_profile c of
      MTau c' => tau_all sealed n c'
    | _ => F)
End

Definition iterf_def:
 (iterf sealed 0 c = c) /\
 (iterf sealed (SUC n) c =
    case next_r (jit_rules sealed) jit_profile c of
      MTau c' => iterf sealed n c'
    | _ => c)
End

Definition xfz_def:
 xfz = EFreeze (EVar buriKLPort$id_key)
End

Definition s_nil_def:
 s_nil = <| heap := []; gvals := []; gfuns := [] |>
End

Definition f_cx_def:
 f_cx = buriKLParse$kw "f"
End

Definition p_cx_def:
 p_cx = buriKLParse$kw "p"
End

Definition sealed_cx_def:
 sealed_cx = [f_cx]
End

Definition D_cx_def:
 D_cx = [(f_cx,FUser [p_cx] (EApp (EVar p_cx) []))]
End

Definition s_cx_def:
 s_cx = <| heap := []; gvals := []; gfuns := D_cx |>
End

Definition q1_def:
 q1 = buriKLParse$kw "x1"
End

Definition q2_def:
 q2 = buriKLParse$kw "x2"
End

Definition q3_def:
 q3 = buriKLParse$kw "x3"
End

Definition q4_def:
 q4 = buriKLParse$kw "x4"
End

Definition a1_def:
 a1 = buriKLParse$kw "a1"
End

Definition a2_def:
 a2 = buriKLParse$kw "a2"
End

Definition a3_def:
 a3 = buriKLParse$kw "a3"
End

Definition d1_def:
 d1 = buriKLParse$kw "d1"
End

Definition d2_def:
 d2 = buriKLParse$kw "d2"
End

Definition sealed_bx_def:
 sealed_bx = [buriJitFrontD$bind_name; buriJitNorm$do_name]
End

Definition D_bx_def:
 D_bx = [(buriJitFrontD$bind_name,FUser [q1;q2;q3;q4] (EApp (EVar q4) []));
         (buriJitNorm$do_name,FUser [d1;d2] (EVar d2))]
End

Definition s_bx_def:
 s_bx = <| heap := []; gvals := []; gfuns := D_bx |>
End

Definition nargs_bx_def:
 nargs_bx = [ENum (NInt 1); ENum (NInt 2); ENum (NInt 3); xfz]
End

Definition e_bx_def:
 e_bx = ELet a1 (ENum (NInt 1)) (ELet a2 (ENum (NInt 2))
          (ELet a3 (ENum (NInt 3)) (EVar buriKLPort$id_key)))
End

Definition reads_id_def:
 reads_id n =
   case n of
     EFreeze x => buriKLParse$bound (buriJitKRef$fv x) buriKLPort$id_key
   | _ => F
End

Definition inl_site_g_def:
 inl_site_g fold letdo D f nargs e <=>
   EVERY (\n. ~reads_id n) nargs /\ buriJitFrontD$inl_site fold letdo D f nargs e
End

Definition bind_site_g_def:
 bind_site_g fold D nargs e <=>
   EVERY (\n. ~reads_id n) nargs /\ buriJitFrontD$bind_site fold D nargs e
End

Definition site_report_def:
 site_report rows =
   let isite_args = FLAT (MAP (\r.
     case D_of rows r.r_name of
       NONE => []
     | SOME D => FLAT (MAP (\((f,m),oe).
         case (oe,buriKLValue$lookup f D) of
           (SOME e,SOME (FUser ps eF)) =>
             (case site_nargs ps eF m e of
                SOME (nargs,_) => [(((D,f),nargs),e)]
              | NONE => [])
         | _ => []) (isites rows r.r_params [] r.r_nf))) rows) in
   let nsites = LENGTH (FLAT (MAP (\r. isites rows r.r_params [] r.r_nf) rows)) in
   let cnt = (\P. LENGTH (FILTER P isite_args)) in
   let bsites = FLAT (MAP (\r.
     case D_of rows r.r_name of
       NONE => []
     | SOME D => FLAT (MAP (\s.
         case bind_args s of SOME a => [((D,a),s)] | NONE => [])
         (subterms r.r_low))) rows) in
   let bcnt = (\P. LENGTH (FILTER P bsites)) in
   [nsites; LENGTH isite_args;
    cnt (\(((D,f),nargs),e). buriJitFrontD$inl_site F F D f nargs e);
    cnt (\(((D,f),nargs),e). inl_site_g F F D f nargs e);
    cnt (\(((D,f),nargs),e). buriJitFrontD$inl_site T F D f nargs e);
    cnt (\(((D,f),nargs),e). inl_site_g T F D f nargs e);
    cnt (\(((D,f),nargs),e). EXISTS reads_id nargs);
    LENGTH bsites;
    bcnt (\((D,a),e). buriJitFrontD$bind_site F D a e);
    bcnt (\((D,a),e). bind_site_g F D a e)]
End

val goals = [
("aeq_lam_cx", ``buriJitFrontD$aeq [] lam_cx0 lam_cx = F``),
 ("aeq_let_cx", ``buriJitFrontD$aeq [] let_cx0 let_cx = F``),
 ("text_eqb_sym", ``!a b. buriKLSyntax$text_eqb a b = buriKLSyntax$text_eqb b a``),
 ("num_eqb_eq", ``!a b. buriJitFrontD$num_eqb a b = T ==> a = b``),
 ("aeq_call", ``!rn f0 f l0 l.
   buriJitFrontD$aeq rn (ECall f0 l0) (ECall f l) = T ==>
   f0 = f /\ LIST_REL (\a0 a. buriJitFrontD$aeq rn a0 a = T) l0 l``),
 ("aeq_app", ``!rn h0 h l0 l.
   buriJitFrontD$aeq rn (EApp h0 l0) (EApp h l) = T ==>
   buriJitFrontD$aeq rn h0 h = T /\
   LIST_REL (\a0 a. buriJitFrontD$aeq rn a0 a = T) l0 l``),
 ("aeq_cond", ``!rn l0 l.
   buriJitFrontD$aeq rn (ECond l0) (ECond l) = T ==>
   LIST_REL (\p0 p. buriJitFrontD$aeq rn (FST p0) (FST p) = T /\
                    buriJitFrontD$aeq rn (SND p0) (SND p) = T) l0 l``),
 ("forallb_Forall'", ``!(p:'a -> bool) l. EVERY p l = T ==> EVERY (\x. p x = T) l``),
("REnv_mono", ``!sealed D k j w w' rn g r0 r.
   j <= k ==> buriJitKRef$wext w w' ==> REnv sealed D k w rn g r0 r ==>
   REnv sealed D j w' rn g r0 r``),
 ("REnv_cons", ``!sealed D k w rn g r0 r x y v0 v.
   REnv sealed D k w rn g r0 r ==> buriJitKRef$VRel sealed D k w v0 v ==>
   REnv sealed D k w ((x,y)::rn) (x::g) ((x,v0)::r0) ((y,v)::r)``),
 ("var_ok_id", ``!rn z y. RnOk rn ==> (buriJitFrontD$var_ok rn z y = T) ==>
   (buriKLSyntax$text_eqb z buriKLPort$id_key = buriKLSyntax$text_eqb y buriKLPort$id_key)``),
 ("REnv_tag", ``!sealed D k w rn g r0 r l0 l.
   RnOk rn ==> REnv sealed D k w rn g r0 r ==> MEM (l0,l) w ==>
   REnv sealed D k w rn g ((buriKLPort$id_key,VVec l0)::r0) ((buriKLPort$id_key,VVec l)::r)``),
 ("below_rel", ``!sealed D k w rn g rho0 rho e0 e.
   aeq_below sealed D k ==> buriJitKRef$wf_world w ==>
   REnv sealed D k w rn g rho0 rho ==> RnOk rn ==>
   (buriJitKRef$scoped g e0 = T) ==> (buriJitFrontD$aeq rn e0 e = T) ==>
   !j w'. j < k ==> buriJitKRef$wext w w' ==> buriJitKRef$ERel sealed D j w' rho0 e0 rho e``),
 ("aeq_step", ``!sealed D. (!k. buriJitKRef$fund_below sealed D k) ==>
   buriJitKRef$prim_compat_statement sealed D ==>
   !k. aeq_below sealed D k ==> aeq_at sealed D k``),
 ("aeq_all", ``!sealed D. (!k. buriJitKRef$fund_below sealed D k) ==>
   buriJitKRef$prim_compat_statement sealed D ==> !k. aeq_at sealed D k``),
 ("aeq_sound_of", ``!sealed D. (!k. buriJitKRef$fund_below sealed D k) ==>
   buriJitKRef$prim_compat_statement sealed D ==> buriJitFrontD$aeq_sound_statement sealed D``),
("aeq_sound", “!sealed D. buriJitFrontD$aeq_sound_statement sealed D”),
 ("chain_final_raise", “!sealed y s.
   chain_ok sealed 1 <|ctl := Eval [] (EVar y); kont := []; mem := s|> = F”),
 ("chain_at", “!sealed N c0 i. chain_ok sealed N c0 = T ==> i <= N ==>
   no_trap (iter sealed i c0).kont = T /\
   not_throw (iter sealed i c0) = T /\
   (i < N ==> is_tau (next_r (jit_rules sealed) jit_profile (iter sealed i c0)) = T) /\
   (i = N ==> is_final (next_r (jit_rules sealed) jit_profile (iter sealed i c0)) = T)”),
 ("resource_user", “!sealed r x. (jit_rules sealed).resource_exn r = SOME x ==>
   ?m. x = XUser m”),
 ("throw_no_trap", “!sealed x f k s. no_trap (f::k) = T ==>
   next_r (jit_rules sealed) jit_profile <|ctl := Throw x; kont := f::k; mem := s|> =
   MTau <|ctl := Throw x; kont := k; mem := s|>”),
 ("Inv_step", “!sealed N c0 c l c'. chain_ok sealed N c0 = T ==>
   Inv sealed N c0 c ==> step_r (jit_rules sealed) jit_profile c l c' ==>
   Inv sealed N c0 c'”),
 ("reach_inv", “!sealed N c0 t c. chain_ok sealed N c0 = T ==>
   srun sealed c0 t c ==> Inv sealed N c0 c”),
 ("no_reach_iter", “!sealed N c0 t s y. chain_ok sealed N c0 = T ==>
   srun sealed c0 t <|ctl := Throw (XUnboundVar y); kont := []; mem := s|> ==> F”),
("reach_ret", “!sealed N c0 t v s. chain_ok sealed N c0 = T ==> buriJitKRef$srun sealed c0 t <|ctl := buriKLControl$Ret v; kont := []; mem := s|> ==> <|ctl := buriKLControl$Ret v; kont := []; mem := s|> = iter sealed N c0”),
("runs_iterf", “!sealed n c. tau_all sealed n c = T ==> buriJitKRef$runs sealed n c [] (iterf sealed n c)”),
("KRef_xfz", “!sealed D. KRef sealed D [] xfz xfz”),
("wf_nil", “wf_world []”),
("KRef_throw", “!sealed D e0 e s n y.
  D_wf sealed D ==> StoreHas D s ==> buriKLValue$store_ok s ==> s.heap = [] ==>
  KRef sealed D [] e0 e ==>
  tau_all sealed n <|ctl := buriKLControl$Eval [] e; kont := []; mem := s|> = T ==>
  iterf sealed n <|ctl := buriKLControl$Eval [] e; kont := []; mem := s|> = <|ctl := buriKLControl$Throw (XUnboundVar y); kont := []; mem := s|> ==>
  ?t s0. buriJitKRef$srun sealed <|ctl := buriKLControl$Eval [] e0; kont := []; mem := s|> t
    <|ctl := buriKLControl$Throw (XUnboundVar y); kont := []; mem := s0|>”),
("KRef_throw_any", “!sealed D e0 e s n y s'.
  D_wf sealed D ==> StoreHas D s ==> buriKLValue$store_ok s ==> s.heap = [] ==>
  KRef sealed D [] e0 e ==>
  tau_all sealed n <|ctl := buriKLControl$Eval [] e; kont := []; mem := s|> = T ==>
  iterf sealed n <|ctl := buriKLControl$Eval [] e; kont := []; mem := s|> = <|ctl := buriKLControl$Throw (XUnboundVar y); kont := []; mem := s'|> ==>
  ?t s0. buriJitKRef$srun sealed <|ctl := buriKLControl$Eval [] e0; kont := []; mem := s|> t
    <|ctl := buriKLControl$Throw (XUnboundVar y); kont := []; mem := s0|>”),
("KRef_ret", “!sealed D e0 e s n v s'.
  D_wf sealed D ==> StoreHas D s ==> buriKLValue$store_ok s ==> s.heap = [] ==>
  KRef sealed D [] e0 e ==>
  tau_all sealed n <|ctl := buriKLControl$Eval [] e; kont := []; mem := s|> = T ==>
  iterf sealed n <|ctl := buriKLControl$Eval [] e; kont := []; mem := s|> = <|ctl := buriKLControl$Ret v; kont := []; mem := s'|> ==>
  ?t v0 s0 w'. buriJitKRef$srun sealed <|ctl := buriKLControl$Eval [] e0; kont := []; mem := s|> t
    <|ctl := buriKLControl$Ret v0; kont := []; mem := s0|> /\ GVal w' v0 v”),
("D_nil_wf", “D_wf [] []”),
("s_nil_has", ``StoreHas [] s_nil``),
  ("s_nil_ok", ``buriKLValue$store_ok s_nil``),
  ("chain_lam", ``chain_ok [] 6 <|ctl := Eval [] lam_cx0; kont := []; mem := s_nil|> = T``),
  ("aeq_lam_cx_not_KRef", ``~KRef [] [] [] lam_cx0 lam_cx``),
  ("chain_let", ``chain_ok [] 7 <|ctl := Eval [] let_cx0; kont := []; mem := s_nil|> = T``),
  ("aeq_let_cx_not_KRef", ``~KRef [] [] [] let_cx0 let_cx``),
  ("D_cx_wf", ``D_wf sealed_cx D_cx``),
  ("s_cx_has", ``StoreHas D_cx s_cx``),
("s_cx_ok", ``buriKLValue$store_ok s_cx``),
 ("inl_site_cx", ``buriJitFrontD$inl_site F F D_cx f_cx [xfz] (EVar buriKLPort$id_key) = T``),
 ("chain_cx", ``chain_ok sealed_cx 7
    <|ctl := buriKLControl$Eval [] (ECall f_cx [xfz]); kont := []; mem := s_cx|> = T``),
 ("cx_not_KRef", ``~buriJitKRef$KRef sealed_cx D_cx [] (ECall f_cx [xfz]) (EVar buriKLPort$id_key)``),
 ("inline_site_unsound", ``~buriJitFrontD$inline_site_sound_statement sealed_cx D_cx``),
 ("D_bx_wf", ``buriJitKRef$D_wf sealed_bx D_bx``),
 ("s_bx_has", ``buriJitKRef$StoreHas D_bx s_bx``),
 ("s_bx_ok", ``buriKLValue$store_ok s_bx``),
("D_bx_do", ``buriJitFrontD$D_has_kernel_do D_bx``),
 ("bind_site_cx", ``buriJitFrontD$bind_site F D_bx nargs_bx e_bx = T``),
 ("chain_bx", ``chain_ok sealed_bx 13
   <|ctl := buriKLControl$Eval [] (ECall buriJitFrontD$bind_name nargs_bx);
     kont := []; mem := s_bx|> = T``),
 ("bx_not_KRef", ``~buriJitKRef$KRef sealed_bx D_bx []
   (ECall buriJitFrontD$bind_name nargs_bx) e_bx``),
 ("bind_site_unsound", ``~buriJitFrontD$bind_site_sound_statement sealed_bx D_bx``),
 ("inl_site_g_inl_site", ``!fold letdo D f nargs e.
   inl_site_g fold letdo D f nargs e = T ==>
   buriJitFrontD$inl_site fold letdo D f nargs e = T``),
 ("bind_site_g_bind_site", ``!fold D nargs e.
   bind_site_g fold D nargs e = T ==> buriJitFrontD$bind_site fold D nargs e = T``),
 ("inl_site_g_cx", ``inl_site_g F F D_cx f_cx [xfz] (EVar buriKLPort$id_key) = F``),
 ("bind_site_g_cx", ``bind_site_g F D_bx nargs_bx e_bx = F``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "forallb_Forall'" then 1 else 0)
 then print ("BURI_GOAL JitFrontInline.JitFrontInline." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontInline.JitFrontInline." goals;
val _ = export_theory();
