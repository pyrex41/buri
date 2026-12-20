open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     pairTheory optionTheory stringTheory buriObservationTheory
     buriJitBytecodeTheory buriJitMachineTheory buriJitLoaderTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLParseTheory buriKLPortTheory
     buriJitLowerRelTheory buriJitLowerCheckTheory buriJitLowerStepTheory
     buriJitLowerStage0Theory buriJitNormTheory buriJitNormStage0Theory
     buriJitFrontDTheory buriJitProfileTheory buriJitKRefTheory buriJitKRefBaseTheory;
val _ = new_theory "buriJitFrontProlog";
val _ = numLib.prefer_num();


Definition do_name_def:
 do_name = buriJitNorm$do_name
End

Type rule = “:((num list) list -> expr -> expr -> bool) -> (num list) list -> expr -> expr -> bool”

Definition forall2b_def:
 (forall2b (f:'a -> 'b -> bool) [] [] <=> T) /\
 (forall2b f (x::xs) (y::ys) <=> f x y /\ forall2b f xs ys) /\
 (forall2b f _ _ <=> F)
End

Definition beq_def:
 (beq 0 tk p4 rn e0 e <=> F) /\
 (beq (SUC fuel) tk p4 rn e0 e <=>
   case (e0,e) of
     (EApp (EVar p) [],rhs) =>
       (if buriJitFrontD$free_in rn p then
          buriKLSyntax$text_eqb p p4 /\
          EVERY (\y. ~buriJitFrontD$hidden rn y) (buriJitKRef$fv rhs) /\
          ~buriKLParse$bound (buriJitKRef$fv rhs) buriKLPort$id_key /\ tk rhs
        else (case rhs of EApp h [] => beq fuel tk p4 rn (EVar p) h | _ => F))
   | (ENum a,ENum b) => buriJitFrontD$num_eqb a b
   | (EStr a,EStr b) => buriKLSyntax$text_eqb a b
   | (ESym a,ESym b) => buriKLSyntax$text_eqb a b
   | (EBool a,EBool b) => (a <=> b)
   | (ENil,ENil) => T
   | (EVar x,EVar y) => ~buriJitFrontD$free_in rn x /\ buriJitFrontD$var_ok rn x y
   | (ELam x b0,ELam y b) => buriJitFrontD$binder_ok x y /\ beq fuel tk p4 ((x,y)::rn) b0 b
   | (ELet x a0 b0,ELet y a b) =>
       buriJitFrontD$binder_ok x y /\ beq fuel tk p4 rn a0 a /\ beq fuel tk p4 ((x,y)::rn) b0 b
   | (ELet x a0 b0,ECall d [a;b]) =>
       buriKLSyntax$text_eqb d do_name /\ ~buriKLParse$bound (buriJitKRef$fv b0) x /\
       beq fuel tk p4 rn a0 a /\ beq fuel tk p4 rn b0 b
   | (EIf c0 a0 b0,EIf c a b) => beq fuel tk p4 rn c0 c /\ beq fuel tk p4 rn a0 a /\ beq fuel tk p4 rn b0 b
   | (EAnd a0 b0,EAnd a b) => beq fuel tk p4 rn a0 a /\ beq fuel tk p4 rn b0 b
   | (EOr a0 b0,EOr a b) => beq fuel tk p4 rn a0 a /\ beq fuel tk p4 rn b0 b
   | (ETrap a0 b0,ETrap a b) => beq fuel tk p4 rn a0 a /\ beq fuel tk p4 rn b0 b
   | (ECond l0,ECond l) =>
       forall2b (\p0 p. beq fuel tk p4 rn (FST p0) (FST p) /\ beq fuel tk p4 rn (SND p0) (SND p)) l0 l
   | (EFreeze a0,EFreeze a) => beq fuel tk p4 rn a0 a
   | (EType a0,EType a) => beq fuel tk p4 rn a0 a
   | (EApp h0 l0,EApp h l) => beq fuel tk p4 rn h0 h /\ forall2b (\u v. beq fuel tk p4 rn u v) l0 l
   | (ECall f0 l0,ECall f l) => buriKLSyntax$text_eqb f0 f /\ forall2b (\u v. beq fuel tk p4 rn u v) l0 l
   | _ => F)
End

Definition gfv_def:
 gfv g e = FILTER (\x. buriKLParse$bound (buriJitKRef$fv e) x) g
End

Definition bind_rule_def:
 bind_rule defs check g e0 e <=>
   case (e0,e) of
     (ECall f [x0;y0;b0;EFreeze ex0],ELet a1 x (ELet a2 y (ELet a3 b n))) =>
       buriKLSyntax$text_eqb f buriJitFrontD$bind_name /\
       (case (buriKLValue$lookup buriJitFrontD$bind_name defs,buriKLValue$lookup do_name defs) of
          (SOME (FUser [p1;p2;p3;p4] eB),SOME (FUser [v1;v2] (EVar v2'))) =>
            ~buriKLSyntax$text_eqb v1 v2 /\ buriKLSyntax$text_eqb v2 v2' /\
            buriKLControl$nodupb [p1;p2;p3;p4] /\ ~buriKLSyntax$text_eqb p4 buriKLPort$id_key /\
            buriJitFrontD$binder_ok p1 a1 /\ buriJitFrontD$binder_ok p2 a2 /\
            buriJitFrontD$binder_ok p3 a3 /\ buriJitFrontD$disjoint [a1;a2;a3] g /\
            check g x0 x /\ check g y0 y /\ check g b0 b /\
            beq (SUC (buriJitFrontD$dsize eB)) (\e'. check (gfv g e') ex0 e')
                p4 [(p3,a3);(p2,a2);(p1,a1)] eB n
        | _ => F)
   | _ => F
End

Definition cf_cut_def:
 cf_cut = kw "shen.cut"
End

Definition cf_when_def:
 cf_when = kw "when"
End

Definition cf_eq_def:
 cf_eq = kw "="
End

Definition cut_call_def:
 cut_call e0 = case e0 of
   ECall f [EVar b; EVar l; EVar kk; EFreeze (ECall h [EBool F; EVar second_b; EVar l2; EVar k2; EVar c])] =>
   if text_eqb f cf_cut /\ text_eqb h cf_when then SOME (((b,l),kk),(((second_b,l2),k2),c)) else NONE
 | _ => NONE
End

Definition cut_body_def:
 cut_body e = case e of
   ELet wv (EApp (EVar p4) []) (EIf (EAnd (ECall eqf [EVar wv1; EBool F]) u) a (EVar wv2)) =>
   if text_eqb wv wv1 /\ text_eqb wv wv2 /\ text_eqb eqf cf_eq then SOME (((p4,wv),u),a) else NONE
 | _ => NONE
End

Definition when_body_def:
 when_body e = case e of EIf (EVar q1) _ (EBool F) => SOME q1 | _ => NONE
End

Definition cut_rule_def:
 cut_rule D (check : num list list -> expr -> expr -> bool) g e0 e <=>
 case (cut_call e0,e) of
   (SOME (((b,l),kk),(((second_b,l2),k2),c)), EIf uT aT (EBool F)) =>
     EVERY (buriKLParse$bound g) [b;l;kk;second_b;l2;k2;c] /\
     (case (buriKLValue$lookup cf_cut D, buriKLValue$lookup cf_when D,
            buriKLValue$lookup cf_eq D, buriKLValue$lookup do_name D) of
        (SOME (FUser [p1;p2;p3;p4] eC), SOME (FUser [q1;_;_;_;_] eW),
         SOME (FPrim PEqual), SOME (FUser [do_first;do_second] (EVar do_second'))) =>
          (case (cut_body eC,when_body eW) of
             (SOME (((p4',wv),u),a),SOME q1') =>
               text_eqb p4 p4' /\ text_eqb q1 q1' /\ nodupb [p1;p2;p3;p4] /\
               ~text_eqb wv p2 /\ ~text_eqb wv p3 /\ ~text_eqb do_first do_second /\ text_eqb do_second do_second' /\
               binder_ok p2 l /\ binder_ok p3 kk /\
               beq (SUC (dsize u)) (\x. F) p2 [(p3,kk);(p2,l)] u uT /\
               beq (SUC (dsize a)) (\x. F) p2 [(p3,kk);(p2,l)] a aT
           | _ => F)
      | _ => F)
 | _ => F
End

Definition cn_def:
 cn t = buriKLSyntax$of_string t
End

Definition cut_unl_def:
 cut_unl = kw "shen.unlocked?"
End

Definition cut_lock_def:
 cut_lock = kw "shen.lock"
End

Definition cut_D_def:
 cut_D = [(cf_cut, FUser [cn "V1"; cn "V2"; cn "V3"; cn "V4"] (ELet (cn "W") (EApp (EVar (cn "V4")) [])
    (EIf (EAnd (ECall cf_eq [EVar (cn "W"); EBool F]) (ECall cut_unl [EVar (cn "V2")]))
         (ECall cut_lock [EVar (cn "V3"); EVar (cn "V2")]) (EVar (cn "W")))));
  (cf_when, FUser [cn "U1"; cn "U2"; cn "U3"; cn "U4"; cn "U5"] (EIf (EVar (cn "U1")) (EApp (EVar (cn "U5")) []) (EBool F)));
  (cf_eq, FPrim PEqual);
  (do_name, FUser [cn "D1"; cn "D2"] (EVar (cn "D2")))]
End

Definition cut_src_def:
 cut_src fb = ECall cf_cut [EVar (cn "B"); EVar (cn "L"); EVar (cn "K");
  EFreeze (ECall cf_when [EBool fb; EVar (cn "B"); EVar (cn "L"); EVar (cn "K"); EVar (cn "C")])]
End

Definition cut_tgt_def:
 cut_tgt = EIf (ECall cut_unl [EVar (cn "L")]) (ECall cut_lock [EVar (cn "K"); EVar (cn "L")]) (EBool F)
End

Definition cut_g_def:
 cut_g = [cn "B"; cn "L"; cn "K"; cn "C"]
End

Definition cut_D_when_true_def:
 cut_D_when_true = MAP (\p. if text_eqb (FST p) cf_when
   then (cf_when, FUser [cn "U1"; cn "U2"; cn "U3"; cn "U4"; cn "U5"] (EIf (EVar (cn "U1")) (EApp (EVar (cn "U5")) []) (EBool T)))
   else p) cut_D
End

Definition cut_D_user_eq_def:
 cut_D_user_eq = MAP (\p. if text_eqb (FST p) cf_eq then (cf_eq, FUser [cn "E1"; cn "E2"] (EBool F)) else p) cut_D
End

Definition chk_sound_def:
 chk_sound sealed D checker <=>
   !g a b. checker g a b ==> buriJitKRef$KRef sealed D g a b
End

Definition rule_sound_def:
 rule_sound sealed D r <=>
   !checker. chk_sound sealed D checker ==>
     !g e0 e. r checker g e0 e ==> buriJitKRef$KRef sealed D g e0 e
End

Definition Inv_def:
 Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e <=>
   k <= kb /\ buriJitKRef$wext wb w /\
   (!x y. MEM x (buriJitKRef$fv e0) ==> ~free_in rn x ==> var_ok rn x y ==>
     ?v0 v. buriKLValue$lookup x rho0 = SOME v0 /\ buriKLValue$lookup y rho = SOME v /\
       buriJitKRef$VRel sealed D k w v0 v) /\
   (MEM p4 (buriJitKRef$fv e0) ==> free_in rn p4 ==>
     buriKLValue$lookup p4 rho0 = SOME (VFrozen ex0 rc0)) /\
   (!z. MEM z (buriJitKRef$fv e) ==> ~hidden rn z ==> z <> id_key ==>
     buriKLValue$lookup z rho = buriKLValue$lookup z rho_b) /\
   (!a b. MEM (a,b) rn ==> a <> id_key /\ b <> id_key)
End

Definition cx_n_def:
 cx_n t = buriKLSyntax$of_string t
End

Definition cx_sealed_def:
 cx_sealed = [buriJitFrontD$bind_name; do_name]
End

Definition cx_D_def:
 cx_D = [(buriJitFrontD$bind_name, FUser [cx_n "p1"; cx_n "p2"; cx_n "p3"; cx_n "p4"] (EApp (EVar (cx_n "p4")) []));
  (do_name, FUser [cx_n "d1"; cx_n "d2"] (EVar (cx_n "d2")))]
End

Definition cx_one_def:
 cx_one = ENum (NInt 1)
End

Definition cx_args_def:
 cx_args = [cx_one; cx_one; cx_one; EFreeze (EVar id_key)]
End

Definition cx_e_def:
 cx_e = ELet (cx_n "a1") cx_one (ELet (cx_n "a2") cx_one (ELet (cx_n "a3") cx_one (EVar id_key)))
End

Definition cx_rho_def:
 cx_rho = [(id_key, VNum (NInt 0))]
End

Definition cx_st_def:
 cx_st = <|heap := []; gvals := []; gfuns := cx_D|>
End

Definition iter_tau_def:
 (iter_tau sealed 0 c = SOME c) /\
 (iter_tau sealed (SUC n) c =
   case iter_tau sealed n c of
     SOME c' => (case buriKLPort$next_r (jit_rules sealed) jit_profile c' of MTau c'' => SOME c'' | _ => NONE)
   | NONE => NONE)
End

Definition no_io_def:
 no_io m <=> case m of MIO _ _ => F | _ => T
End

Definition dx_v_def:
 dx_v t = EVar (cn t)
End

Definition dx_deref_def:
 dx_deref = buriKLParse$kw "shen.deref"
End

Definition dx_lazy_def:
 dx_lazy = buriKLParse$kw "shen.lazyderef"
End

Definition dx_pvar_def:
 dx_pvar = buriKLParse$kw "shen.pvar?"
End

Definition dx_same_def:
 dx_same = buriKLParse$kw "shen-jit.same?"
End

Definition dx_follow_def:
 dx_follow v1 v2 rec = ELet (cn "W") (ECall (buriKLParse$kw "<-address") [dx_v v2; ECall (buriKLParse$kw "<-address") [dx_v v1; ENum (NInt 1)]])
   (EIf (ECall (buriKLParse$kw "=") [dx_v "W"; ESym (buriKLParse$kw "shen.-null-")]) (dx_v v1) (ECall rec [dx_v "W"; dx_v v2]))
End

Definition dx_D_def:
 dx_D = [(dx_pvar, FUser [cn "V"] (EAnd (ECall (buriKLParse$kw "absvector?") [dx_v "V"])
     (ECall (buriKLParse$kw "=") [ETrap (ECall (buriKLParse$kw "<-address") [dx_v "V"; ENum (NInt 0)]) (ELam (cn "Z") (ESym (buriKLParse$kw "shen.not-pvar")));
                      ESym (buriKLParse$kw "shen.pvar")])));
  (dx_lazy, FUser [cn "V1"; cn "V2"] (EIf (ECall dx_pvar [dx_v "V1"]) (dx_follow "V1" "V2" dx_lazy) (dx_v "V1")));
  (dx_deref, FUser [cn "V1"; cn "V2"] (ECond
     [(ECall (buriKLParse$kw "cons?") [dx_v "V1"],
       ECall (buriKLParse$kw "cons") [ECall dx_deref [ECall (buriKLParse$kw "hd") [dx_v "V1"]; dx_v "V2"]; ECall dx_deref [ECall (buriKLParse$kw "tl") [dx_v "V1"]; dx_v "V2"]]);
      (EBool T, EIf (ECall dx_pvar [dx_v "V1"]) (dx_follow "V1" "V2" dx_deref) (dx_v "V1"))]));
  (buriJitFrontD$deref_eq_name, FUser [cn "X"; cn "Y"; cn "Bd"] (ELet (cn "A") (ECall dx_lazy [dx_v "X"; dx_v "Bd"])
     (ELet (cn "B") (ECall dx_lazy [dx_v "Y"; dx_v "Bd"])
       (EIf (EAnd (ECall (buriKLParse$kw "cons?") [dx_v "A"]) (ECall (buriKLParse$kw "cons?") [dx_v "B"]))
         (EOr (ECall dx_same [dx_v "A"; dx_v "B"])
              (EAnd (ECall buriJitFrontD$deref_eq_name [ECall (buriKLParse$kw "hd") [dx_v "A"]; ECall (buriKLParse$kw "hd") [dx_v "B"]; dx_v "Bd"])
                    (ECall buriJitFrontD$deref_eq_name [ECall (buriKLParse$kw "tl") [dx_v "A"]; ECall (buriKLParse$kw "tl") [dx_v "B"]; dx_v "Bd"])))
         (ECall (buriKLParse$kw "=") [dx_v "A"; dx_v "B"])))))]
End

Definition dx_sealed_def:
 dx_sealed = MAP FST dx_D
End

Definition dx_prims_def:
 dx_prims = MAP (\p. (buriKLParse$kw (prim_name p), FPrim p)) [PConsP; PEqual; PHd; PTl; PCons; PAbsvectorP; PAddressGet]
End

Definition dx_st_def:
 dx_st = <|heap := []; gvals := []; gfuns := (dx_D ++ dx_prims)|>
End

Definition dx_lets_def:
 dx_lets body = ELet (cn "X") (ECall (buriKLParse$kw "cons") [ENum (NInt 1); ENil]) (ELet (cn "Y") (ECall (buriKLParse$kw "cons") [ENum (NInt 2); ENil])
   (ELet (cn "Bd") ENil body))
End

Definition dx_src_def:
 dx_src = dx_lets (ECall (buriKLParse$kw "=") [ECall dx_deref [dx_v "X"; dx_v "Bd"]; ECall dx_deref [dx_v "Y"; dx_v "Bd"]])
End

Definition dx_tgt_def:
 dx_tgt = dx_lets (ECall buriJitFrontD$deref_eq_name [dx_v "X"; dx_v "Y"; dx_v "Bd"])
End

Definition dx_tgt_steps_def:
 dx_tgt_steps = (78:num)
End

Definition dx_src_steps_def:
 dx_src_steps = (150:num)
End

Definition cut_name_def:
 cut_name = buriKLParse$kw "shen.cut"
End

Definition when_name_def:
 when_name = buriKLParse$kw "when"
End

Definition deref_name_def:
 deref_name = buriKLParse$kw "shen.deref"
End

Definition is_cut_frozen_def:
 is_cut_frozen e <=> case e of
 | ECall f [_; _; _; EFreeze _] => buriKLSyntax$text_eqb f cut_name | _ => F
End

Definition is_cut_fail_def:
 is_cut_fail e <=> case e of
 | ECall f [_; _; _; EFreeze (ECall h _)] => buriKLSyntax$text_eqb f cut_name /\ buriKLSyntax$text_eqb h when_name | _ => F
End

Definition is_deref_eq_def:
 is_deref_eq e <=> case e of
 | ECall f [ECall deref_first [_; _]; ECall deref_second [_; _]] => buriKLSyntax$text_eqb f (buriKLParse$kw "=") /\ buriKLSyntax$text_eqb deref_first deref_name /\ buriKLSyntax$text_eqb deref_second deref_name
 | _ => F
End

Definition is_unified_now_def:
 is_unified_now e <=> case e of
 | ECall f [_; _; _; _; _; EFreeze _] => buriKLSyntax$text_eqb f (buriKLParse$kw "is") \/ buriKLSyntax$text_eqb f (buriKLParse$kw "is!") | _ => F
End

Definition shape_count_def:
 shape_count P bs =
 (LENGTH (FILTER (\b. EXISTS P (subterms b)) bs),
  FOLDL (\n b. n + LENGTH (FILTER P (subterms b))) 0 bs)
End

Definition src_bodies_def:
 src_bodies fs =
 FLAT (MAP (\f. case parse [] (to_value f) of SOME (EDefun _ _ b) => [b] | _ => []) fs)
End

Definition prolog_scan_def:
 prolog_scan fs =
 let bs = src_bodies fs in
 [("bodies", (LENGTH bs, LENGTH fs));
  ("cut_frozen", shape_count is_cut_frozen bs); ("cut_fail", shape_count is_cut_fail bs);
  ("deref_eq", shape_count is_deref_eq bs); ("bound_now", shape_count frozen_bind bs);
  ("bound_let", shape_count let_frozen_bind bs); ("unified_now", shape_count is_unified_now bs)]
End

Definition bind_rule_report_def:
 bind_rule_report rows =
   FLAT (MAP (\r.
     let cs = FLAT (MAP (\s. case bind_args s of SOME a => [(a,s)] | NONE => [])
                          (subterms r.r_low)) in
     case cs of [] => [] | _ =>
       [((buriJitNormStage0$show r.r_name,LENGTH cs),
         case D_of rows r.r_name of
           SOME d => LENGTH (FILTER (\p. bind_rule d (\x y z. T) [] (ECall buriJitFrontD$bind_name (FST p)) (SND p)) cs)
         | NONE => 0)]) rows)
End

Definition bind_rule_run_def:
 bind_rule_run fs ns ss =
 case rows_of fs ns ss of SOME rows => bind_rule_report rows | NONE => []
End

val goals = [
("cut_rule_accepts", ``
   cut_rule cut_D (\g x y. F) cut_g (cut_src F) cut_tgt = T``),
 ("cut_rule_rejects_when_true", ``
   cut_rule cut_D (\g x y. T) cut_g (cut_src T) cut_tgt = F``),
 ("cut_rule_rejects_swap", ``
   cut_rule cut_D (\g x y. T) cut_g (cut_src F)
     (EIf (ECall cut_unl [EVar (cn "L")])
          (ECall cut_lock [EVar (cn "L"); EVar (cn "K")])
          (EBool F)) = F``),
 ("cut_rule_rejects_scope", ``
   cut_rule cut_D (\g x y. T) [cn "L"; cn "K"] (cut_src F) cut_tgt = F``),
 ("cut_rule_rejects_when_body", ``
   cut_rule cut_D_when_true (\g x y. T) cut_g (cut_src F) cut_tgt = F``),
 ("cut_rule_rejects_user_eq", ``
   cut_rule cut_D_user_eq (\g x y. T) cut_g (cut_src F) cut_tgt = F``),
 ("bound_iff", ``
   !l x. (buriKLParse$bound l x = T) <=> MEM x l``),
 ("num_eqb_eq", ``
   !a b. (buriJitFrontD$num_eqb a b = T) ==> a = b``),
("free_in_cons", “!x y rn z. buriJitFrontD$free_in ((x,y)::rn) z =
 (~buriKLSyntax$text_eqb x z /\ buriJitFrontD$free_in rn z)”),
("hidden_cons", “!x y rn z. buriJitFrontD$hidden ((x,y)::rn) z =
 (buriKLSyntax$text_eqb y z \/ buriJitFrontD$hidden rn z)”),
("var_ok_bound", “!rn x y. buriJitFrontD$var_ok rn x y = T ==>
 buriJitFrontD$free_in rn x = F ==> MEM (x,y) rn”),
("lookup_cons_ne", “!x y (v:'a) rho. x <> y ==>
 buriKLValue$lookup x ((y,v)::rho) = buriKLValue$lookup x rho”),
("lookup_cons_eq", “!x (v:'a) rho. buriKLValue$lookup x ((x,v)::rho) = SOME v”),
("In_fv_filter", “!x y l. MEM y (FILTER (\z. ~buriKLSyntax$text_eqb z x) l) <=> MEM y l /\ y <> x”),
("forall2b_sound", “!(f:'a -> 'b -> bool) Q l0 l.
 (!a b. MEM a l0 ==> MEM b l ==> f a b = T ==> Q a b) ==>
 forall2b f l0 l = T ==> LIST_REL Q l0 l”),
("lookup_tags", “!(t:(num list # 'a) list) r z.
 (!y. MEM y (MAP FST t) ==> y = buriKLPort$id_key) ==> z <> buriKLPort$id_key ==>
 buriKLValue$lookup z (t ++ r) = buriKLValue$lookup z r”),
("binder_ok_ne", “!x y. buriJitFrontD$binder_ok x y = T ==>
 x <> buriKLPort$id_key /\ y <> buriKLPort$id_key”),
("ObsT_throw_tgt", “!sealed k w f x K0 K s0 s. buriJitKRefBase$nontrap f = T ==>
 buriJitKRef$ObsT sealed k w <|ctl := Throw x; kont := K0; mem := s0|> <|ctl := Throw x; kont := K; mem := s|> ==>
 buriJitKRef$ObsT sealed (SUC k) w <|ctl := Throw x; kont := K0; mem := s0|> <|ctl := Throw x; kont := f::K; mem := s|>”),
("ObsT_throw_src", “!sealed k w f0 x K0 c s0. buriJitKRefBase$nontrap f0 = T ==>
 buriJitKRef$ObsT sealed k w <|ctl := Throw x; kont := K0; mem := s0|> c ==>
 buriJitKRef$ObsT sealed k w <|ctl := Throw x; kont := f0::K0; mem := s0|> c”),
("next_do", “!sealed D v1 v2. MEM (buriJitNorm$do_name,FUser [v1;v2] (EVar v2)) D ==>
 !s a v rho K. buriJitKRef$StoreHas D s ==>
 buriKLPort$next_r (buriJitProfile$jit_rules sealed) buriJitProfile$jit_profile
 <|ctl := Ret v; kont := KCallArgs buriJitNorm$do_name [a] [] rho::K; mem := s|> =
 MTau <|ctl := Eval [(v1,a);(v2,v)] (EVar v2); kont := K; mem := s|>”),
("lookup_do", “!D v1 v2.
   MEM (do_name,FUser [v1;v2] (EVar v2)) D ==> v1 <> v2 ==>
   !a v : buriKLValue$value. buriKLValue$lookup v2 [(v1,a);(v2,v)] = SOME v”),
 ("KRel_do_tail", “!sealed D v1 v2.
   MEM (do_name,FUser [v1;v2] (EVar v2)) D ==> v1 <> v2 ==>
   !k w K0 K a rho. KRel sealed D k w K0 K ==>
   KRel sealed D k w K0 (KCallArgs do_name [a] [] rho::K)”),
 ("ERel_letdo", “!sealed D v1 v2.
   MEM (do_name,FUser [v1;v2] (EVar v2)) D ==> v1 <> v2 ==>
   !k w x a0 b0 rho0 a b rho. ERel sealed D k w rho0 a0 rho a ==>
   (!j w' v0. j <= k ==> wext w w' ==> ERel sealed D j w' ((x,v0)::rho0) b0 rho b) ==>
   ERel sealed D k w rho0 (ELet x a0 b0) rho (ECall do_name [a;b])”),
 ("Inv_mono", “!sealed D p4 ex0 rc0 rho_b kb wb k j w w' rn rho0 rho e0 e.
   j <= k ==> wext w w' ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb j w' rn rho0 rho e0 e”),
 ("Inv_sub", “!sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e e0' e'.
   (!z. MEM z (fv e0') ==> MEM z (fv e0)) ==>
   (!z. MEM z (fv e') ==> MEM z (fv e)) ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0' e'”),
 ("Inv_bind", “!sealed D p4 ex0 rc0 rho_b kb wb. p4 <> id_key ==>
   !k w rn rho0 rho e0 e x y b0 b v0 v t0 t.
   (!z. MEM z (MAP FST t0) ==> z = id_key) ==>
   (!z. MEM z (MAP FST t) ==> z = id_key) ==>
   binder_ok x y ==>
   (!z. MEM z (fv b0) ==> z <> x ==> MEM z (fv e0)) ==>
   (!z. MEM z (fv b) ==> z <> y ==> MEM z (fv e)) ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e ==>
   VRel sealed D k w v0 v ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w ((x,y)::rn)
     ((x,v0)::(t0 ++ rho0)) ((y,v)::(t ++ rho)) b0 b”),
 ("Inv_tag", “!sealed D p4 ex0 rc0 rho_b kb wb. p4 <> id_key ==>
   !k w rn rho0 rho e0 e b0 b t0 t.
   (!z. MEM z (MAP FST t0) ==> z = id_key) ==>
   (!z. MEM z (MAP FST t) ==> z = id_key) ==>
   (!z. MEM z (fv b0) ==> MEM z (fv e0)) ==>
   (!z. MEM z (fv b) ==> MEM z (fv e)) ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn (t0 ++ rho0) (t ++ rho) b0 b”),
 ("Inv_dead", “!sealed D p4 ex0 rc0 rho_b kb wb. p4 <> id_key ==>
   !k w rn rho0 rho e0 e x v0 b0 b. ~MEM x (fv b0) ==>
   (!z. MEM z (fv b0) ==> MEM z (fv e0)) ==>
   (!z. MEM z (fv b) ==> MEM z (fv e)) ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn ((x,v0)::rho0) rho b0 b”),
("fund_k", ``!sealed D. D_wf sealed D ==> !k. fund_below sealed D k``),
 ("in_fv_sub_list", ``!a l z. MEM a l ==> MEM z (buriJitKRef$fv a) ==> MEM z (fv_args l)``),
 ("in_fv_cond", ``!p l z. MEM p l ==>
   (MEM z (buriJitKRef$fv (FST p)) \/ MEM z (buriJitKRef$fv (SND p))) ==>
   MEM z (fv_clauses l)``),
 ("beq_sound", ``!sealed D. D_wf sealed D ==>
   !tk p4 ex0 rc0 rho_b g kb wb.
   (!e. tk e = T ==> KRef sealed D (gfv g e) ex0 e) ==>
   (!x. MEM x g ==> x <> id_key ==>
     ?v0 v. buriKLValue$lookup x rc0 = SOME v0 /\ buriKLValue$lookup x rho_b = SOME v /\
       VRel sealed D kb wb v0 v) ==>
   p4 <> id_key ==>
   !v1 v2. MEM (do_name,FUser [v1;v2] (EVar v2)) D ==> v1 <> v2 ==>
   !fuel rn e0 e k w rho0 rho. beq fuel tk p4 rn e0 e = T ==>
   Inv sealed D p4 ex0 rc0 rho_b kb wb k w rn rho0 rho e0 e ==>
   ERel sealed D k w rho0 e0 rho e``),
 ("len_app'", ``!l1 l2:'a list. LENGTH (l1 ++ l2) = LENGTH l1 + LENGTH l2``),
 ("len_rev'", ``!l:'a list. LENGTH (REVERSE l) = LENGTH l``),
 ("lookup_some_In", ``!x l (v:'a). buriKLValue$lookup x l = SOME v ==> MEM (x,v) l``),
 ("text_eqb_false", ``!a b. text_eqb a b = F ==> a <> b``),
 ("EnvRel_notin", ``!sealed D k w g rho0 rho y v. ~MEM y g ==>
   EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   EnvRel_with (VRel sealed D k) w g rho0 ((y,v)::rho)``),
 ("next_ca_call", ``!sealed v g done rho ks s.
   next_r (jit_rules sealed) jit_profile
     <|ctl := Ret v; kont := KCallArgs g done [] rho::ks; mem := s|> =
   call_named_r (jit_rules sealed) jit_profile g (REVERSE (v::done)) ks s``),
 ("next_ELet", ``!sealed r y a body ks s.
   next_r (jit_rules sealed) jit_profile
     <|ctl := Eval r (ELet y a body); kont := ks; mem := s|> =
   MTau <|ctl := Eval r a; kont := KLet y body r::ks; mem := s|>``),
 ("KRel_ca_let", ``!sealed D k w f done0 a0 rest0 rho0 x y a body rho ks0 ks.
   KRel sealed D k w ks0 ks ==>
   (!j w' v0 v. j <= k ==> wext w w' ==> VRel sealed D j w' v0 v ==>
     ERel sealed D j w' rho0 a0 ((x,v)::rho) a /\
     KRel sealed D j w' (KCallArgs f (v0::done0) rest0 rho0::ks0)
       (KLet y body ((x,v)::rho)::ks)) ==>
   KRel sealed D k w (KCallArgs f done0 (a0::rest0) rho0::ks0)
     (KLet x (ELet y a body) rho::ks)``),
("KRel_ca_last", ``!sealed D k w f ps eB done0 ex rho0 x n rho k0 k1.
 MEM (f,FUser ps eB) D ==> LENGTH ps = SUC (SUC (LENGTH done0)) ==>
 KRel sealed D k w k0 k1 ==>
 (!j w' v0 v l. j <= k ==> wext w w' ==> VRel sealed D j w' v0 v ==>
   ERel sealed D j w' (ZIP (ps,REVERSE (VFrozen ex ((buriKLPort$id_key,buriKLValue$VVec l)::rho0)::v0::done0))) eB ((x,v)::rho) n) ==>
 KRel sealed D k w (KCallArgs f done0 [EFreeze ex] rho0::k0) (KLet x n rho::k1)``),
("bind_rule_inv", ``!D check g e0 e. bind_rule D check g e0 e ==>
 ?x0 y0 b0 ex0 a1 x a2 y a3 b n p1 p2 p3 p4 eB v1 v2.
 e0 = ECall bind_name [x0;y0;b0;EFreeze ex0] /\ e = ELet a1 x (ELet a2 y (ELet a3 b n)) /\
 buriKLValue$lookup bind_name D = SOME (FUser [p1;p2;p3;p4] eB) /\
 buriKLValue$lookup do_name D = SOME (FUser [v1;v2] (EVar v2)) /\
 ~buriKLSyntax$text_eqb v1 v2 /\ buriKLControl$nodupb [p1;p2;p3;p4] /\
 ~buriKLSyntax$text_eqb p4 buriKLPort$id_key /\
 binder_ok p1 a1 /\ binder_ok p2 a2 /\ binder_ok p3 a3 /\ disjoint [a1;a2;a3] g /\
 check g x0 x /\ check g y0 y /\ check g b0 b /\
 beq (SUC (dsize eB)) (\e'. check (gfv g e') ex0 e') p4 [(p3,a3);(p2,a2);(p1,a1)] eB n``),
("bind_rule_sound", ``!sealed D. D_wf sealed D ==> rule_sound sealed D (bind_rule D)``),
("ERel_push_run", ``!sealed D k w rho0 e0 rho e rho0' e0' rho' e' push0 push.
 (!k0 s0. StoreHas D s0 ==> srun sealed <|ctl := Eval rho0 e0; kont := k0; mem := s0|> []
   <|ctl := Eval rho0' e0'; kont := push0 k0; mem := s0|>) ==>
 (!k1 s. next_r (jit_rules sealed) jit_profile <|ctl := Eval rho e; kont := k1; mem := s|> =
   MTau <|ctl := Eval rho' e'; kont := push k1; mem := s|>) ==>
 (!j w' k0 k1. j < k ==> wext w w' ==> KRel sealed D j w' k0 k1 ==> KRel sealed D j w' (push0 k0) (push k1)) ==>
 (!j w'. j < k ==> wext w w' ==> ERel sealed D j w' rho0' e0' rho' e') ==>
 ERel sealed D k w rho0 e0 rho e``),
("asbool_some", ``!v b. buriJitKRefBase$asbool v = SOME b ==> v = buriKLValue$VBool b``),
("KRel_andr_if", ``!sealed D k w a0 b0 rho0 a b rho k0 k1.
 KRel sealed D k w k0 k1 ==> ERel sealed D k w rho0 a0 rho a ==> ERel sealed D k w rho0 b0 rho b ==>
 KRel sealed D k w (KAndR::KIf a0 b0 rho0::k0) (KIf a b rho::k1)``),
("call_eq_ff", ``!sealed k1 s. buriKLValue$lookup cf_eq s.gfuns = SOME (FPrim PEqual) ==>
 call_named_r (jit_rules sealed) jit_profile cf_eq [buriKLValue$VBool F;buriKLValue$VBool F] k1 s =
 MTau <|ctl := Ret (buriKLValue$VBool T); kont := k1; mem := s|>``),
("cut_run2", ``!sealed D rho' wv u a k0 s. StoreHas D s ==> MEM (cf_eq,FPrim PEqual) D ==>
 buriKLValue$lookup wv rho' = SOME (buriKLValue$VBool F) ==>
 srun sealed <|ctl := Eval rho' (EIf (EAnd (ECall cf_eq [EVar wv;EBool F]) u) a (EVar wv)); kont := k0; mem := s|> []
 <|ctl := Eval rho' u; kont := KAndR::KIf a (EVar wv) rho'::k0; mem := s|>``),
("cut_run", ``!sealed D rho0 b l kk b2 l2 k2 c vb vl vk K0 s0 p1 p2 p3 p4 wv u a q1 q2 q3 q4 q5 tw.
   StoreHas D s0 ==>
   MEM (cf_cut,FUser [p1;p2;p3;p4] (ELet wv (EApp (EVar p4) [])
     (EIf (EAnd (ECall cf_eq [EVar wv;EBool F]) u) a (EVar wv)))) D ==>
   MEM (cf_when,FUser [q1;q2;q3;q4;q5] (EIf (EVar q1) tw (EBool F))) D ==>
   p4 <> p1 ==> p4 <> p2 ==> p4 <> p3 ==>
   buriKLValue$lookup b rho0 = SOME vb ==>
   buriKLValue$lookup l rho0 = SOME vl ==>
   buriKLValue$lookup kk rho0 = SOME vk ==>
   (!x. MEM x [b2;l2;k2;c] ==> ?v. buriKLValue$lookup x (tagged_env rho0 s0) = SOME v) ==>
   srun sealed <|ctl := Eval rho0 (ECall cf_cut [EVar b;EVar l;EVar kk;
     EFreeze (ECall cf_when [EBool F;EVar b2;EVar l2;EVar k2;EVar c])]);
     kont := K0; mem := s0|> []
     <|ctl := Eval ((wv,buriKLValue$VBool F)::ZIP ([p1;p2;p3;p4],
       [vb;vl;vk;VFrozen (ECall cf_when [EBool F;EVar b2;EVar l2;EVar k2;EVar c]) (tagged_env rho0 s0)]))
       (EIf (EAnd (ECall cf_eq [EVar wv;EBool F]) u) a (EVar wv));
       kont := K0; mem := with_cell s0|>``),
 ("cut_call_inv", ``!e0 b l kk b2 l2 k2 c.
   cut_call e0 = SOME (((b,l),kk),(((b2,l2),k2),c)) ==>
   e0 = ECall cf_cut [EVar b;EVar l;EVar kk;
     EFreeze (ECall cf_when [EBool F;EVar b2;EVar l2;EVar k2;EVar c])]``),
 ("cut_body_inv", ``!e p4 wv u a. cut_body e = SOME (((p4,wv),u),a) ==>
   e = ELet wv (EApp (EVar p4) [])
     (EIf (EAnd (ECall cf_eq [EVar wv;EBool F]) u) a (EVar wv))``),
 ("when_body_inv", ``!e q1. when_body e = SOME q1 ==> ?tw. e = EIf (EVar q1) tw (EBool F)``),
 ("cut_rule_sound", ``!sealed D. D_wf sealed D ==> rule_sound sealed D (cut_rule D)``),
 ("cx_bind_site", ``bind_site F cx_D cx_args cx_e = T``),
 ("bind_rule_rejects_id_key", ``bind_rule cx_D (\g x y. T) [id_key] (ECall bind_name cx_args) cx_e = F``),
 ("runs_snoc", ``!sealed n c t c' c''. runs sealed n c t c' ==>
   next_r (jit_rules sealed) jit_profile c' = MTau c'' ==> runs sealed (SUC n) c t c''``),
 ("iter_runs", ``!sealed n c c'. iter_tau sealed n c = SOME c' ==> runs sealed n c [] c'``),
 ("iter_none", ``!sealed n c. iter_tau sealed n c = NONE ==> iter_tau sealed (SUC n) c = NONE``),
 ("iter_none_ge", ``!sealed m c. iter_tau sealed m c = NONE ==> !i. m <= i ==> iter_tau sealed i c = NONE``),
 ("star_reach", ``!sealed c0 m.
   (!i c. i <= m ==> iter_tau sealed i c0 = SOME c ==>
     no_io (next_r (jit_rules sealed) jit_profile c) = T /\ EVERY nontrap c.kont = T) ==>
   iter_tau sealed (SUC m) c0 = NONE ==>
   !t c. srun sealed c0 t c ==>
     (?i. i <= m /\ iter_tau sealed i c0 = SOME c) \/
     (?x ks s. c = <|ctl := Throw x; kont := ks; mem := s|> /\ EVERY nontrap ks = T)``),
("bind_site_unsound", ``~buriJitFrontD$bind_site_sound_statement cx_sealed cx_D``),
 ("dx_src_shape", ``
   EXISTS (\e. case e of
      ECall f [ECall deref_first [_;_]; ECall deref_second [_;_]] =>
        buriKLSyntax$text_eqb f (buriKLParse$kw "=") /\
        buriKLSyntax$text_eqb deref_first dx_deref /\ buriKLSyntax$text_eqb deref_second dx_deref
    | _ => F) (buriJitFrontD$subterms dx_src) = T``),
 ("star_reach_user", ``
   !sealed c0 m.
     (!i c. i <= m ==> iter_tau sealed i c0 = SOME c ==>
       no_io (next_r (jit_rules sealed) jit_profile c) = T /\
       EVERY buriJitKRefBase$nontrap c.kont = T) ==>
     iter_tau sealed (SUC m) c0 = NONE ==>
     !t c. buriJitKRef$srun sealed c0 t c ==>
       (?i. i <= m /\ iter_tau sealed i c0 = SOME c) \/
       (?msg k s. c = <|ctl := Throw (XUser msg); kont := k; mem := s|> /\
                   EVERY buriJitKRefBase$nontrap k = T)``),
 ("deref_eq_unsound", ``~buriJitKRef$KRef dx_sealed dx_D [] dx_src dx_tgt``),
 ("dx_src_false", ``
   iter_tau dx_sealed dx_src_steps <|ctl := Eval [] dx_src; kont := []; mem := dx_st|> =
     SOME <|ctl := Ret (buriKLValue$VBool F); kont := []; mem := dx_st|>``),
 ("scan_cut_fail", ``is_cut_fail (ECall cut_name [EVar (buriKLParse$kw "B"); EVar (buriKLParse$kw "L"); EVar (buriKLParse$kw "K");
  EFreeze (ECall when_name [EBool F; EVar (buriKLParse$kw "B"); EVar (buriKLParse$kw "L"); EVar (buriKLParse$kw "K"); EVar (buriKLParse$kw "C")])]) = T``),
 ("scan_deref_eq", ``is_deref_eq (ECall (buriKLParse$kw "=") [ECall deref_name [EVar (buriKLParse$kw "X"); EVar (buriKLParse$kw "B")];
  ECall deref_name [EVar (buriKLParse$kw "Y"); EVar (buriKLParse$kw "B")]]) = T``),
 ("bind_rule_not_cut_fail", ``!D rec g e. bind_rule D rec g (ECall cut_name [EVar (buriKLParse$kw "B"); EVar (buriKLParse$kw "L"); EVar (buriKLParse$kw "K");
  EFreeze (ECall when_name [EBool F; EVar (buriKLParse$kw "B"); EVar (buriKLParse$kw "L"); EVar (buriKLParse$kw "K"); EVar (buriKLParse$kw "C")])]) e = F``),
 ("bind_rule_not_deref_eq", ``!D rec g e. bind_rule D rec g (ECall (buriKLParse$kw "=") [ECall deref_name [EVar (buriKLParse$kw "X"); EVar (buriKLParse$kw "B")];
  ECall deref_name [EVar (buriKLParse$kw "Y"); EVar (buriKLParse$kw "B")]]) e = F``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) =
   (if id = "forall2b_sound" then 2 else if List.exists (fn n => id = n)
     ["lookup_cons_ne","lookup_cons_eq","lookup_tags","len_app'","len_rev'","lookup_some_In"] then 1 else 0)
 then print ("BURI_GOAL JitFrontProlog.JitFrontProlog." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontProlog.JitFrontProlog." goals;
val _ = export_theory();
