open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKTermTheory buriKLParseTheory buriJitEqBudgetTheory buriJitEqBudgetStepTheory buriJitEqBudgetCoreTheory buriJitKTermBaseTheory;
val _ = new_theory "buriJitKTermPrim";
val _ = numLib.prefer_num();

Definition pargs_def:
 pargs scope v = buriKLParse$parse_args (buriKLParse$parse scope) v
End

Definition pclauses_def:
 pclauses scope v = buriKLParse$parse_clauses (buriKLParse$parse scope) v
End

Definition vsize_def:
 (vsize (VCons a d) = SUC (vsize a + vsize d)) /\
 (vsize _ = 1)
End

Definition shape_def:
 shape sealed D k w v0 v <=>
  case v0 of
    VNum n => v = VNum n
  | VSym x => v = VSym x
  | VBool b => v = VBool b
  | VStr txt => v = VStr txt
  | VNil => v = VNil
  | VStream x => v = VStream x
  | VExn x => v = VExn x
  | VCons a0 tail0 => (?a d. v = VCons a d /\
      buriJitKTerm$VRel sealed D k w a0 a /\ buriJitKTerm$VRel sealed D k w tail0 d)
  | VVec l0 => (?l. v = VVec l /\ MEM (l0,l) w)
  | VLam _ _ r0 => (?x b r. v = VLam x b r /\ buriJitKTerm$same_id w r0 r)
  | VFrozen _ r0 => (?b r. v = VFrozen b r /\ buriJitKTerm$same_id w r0 r)
  | VPartial f as0 => (?as1. v = VPartial f as1 /\
      LIST_REL (buriJitKTerm$VRel sealed D k w) as0 as1)
End

Definition prim_param_def:
 prim_param sealed D k w p <=> !args0 args s0 s.
   LIST_REL (VRel sealed D k w) args0 args ==> SRel sealed D k w s0 s ==>
   PrimOutRel sealed D k w (prim_rule_r (jit_rules_nr sealed) jit_profile p args0 s0)
                           (prim_rule_r (jit_rules_nr sealed) jit_profile p args s)
End

Definition fam_arith_def:
 fam_arith = [PAdd; PSub; PMul; PDiv; PGt; PLt; PGe; PLe; PNumberP; PStringToN]
End

Definition fam_data_def:
 fam_data = [PCons; PHd; PTl; PConsP; PPos; PTlstr; PCn; PStr; PStringP; PNToString; PIntern]
End

Definition fam_io_def:
 fam_io = [PReadByte; PWriteByte; POpen; PClose; PGetTime]
End

Definition fam_error_def:
 fam_error = [PSimpleError; PErrorToString]
End

Definition fam_vector_def:
 fam_vector = [PAbsvector; PAddressSet; PAddressGet; PAbsvectorP]
End

Definition fam_globals_def:
 fam_globals = [PValue; PSet]
End

Definition fam_eq_def:
 fam_eq = [PEqual]
End

Definition fam_eval_def:
 fam_eval = [PEvalKL]
End

Definition rule_param_def:
 rule_param sealed D rule <=> !k w args0 args s0 s.
   LIST_REL (VRel sealed D k w) args0 args ==> SRel sealed D k w s0 s ==>
   PrimOutRel sealed D k w (rule jit_profile args0 s0) (rule jit_profile args s)
End

val goals = [
("eq_cons_unfold", ``!R P H d a1 a2 b1 b2.
   eq_depth_r R P H (SUC d) (VCons a1 a2) (VCons b1 b2) =
   (case eq_depth_r R P H (SUC d) a1 b1 of
      SOME T => eq_depth_r R P H (SUC d) a2 b2
    | SOME F => SOME F | NONE => NONE)``),
 ("eq_vec_unfold", ``!R P H d l1 l2.
   eq_depth_r R P H (SUC d) (VVec l1) (VVec l2) =
   (if l1 = l2 then SOME T else
      case oEL l1 H of NONE => NONE | SOME xs =>
      (case oEL l2 H of NONE => NONE | SOME ys =>
         buriKLValue$list_eq (eq_depth_r R P H d) xs ys))``),
 ("eqb_bij", ``!w. wf_world w ==> !a0 a b0 b.
   MEM (a0,a) w ==> MEM (b0,b) w ==> ((a0 = b0) = (a = b))``),
 ("opaque_rel", ``!sealed w. wf_world w ==> !a0 a b0 b.
   GVal w a0 a ==> GVal w b0 b ==>
   eq_opaque_r (jit_rules_nr sealed) a0 b0 = eq_opaque_r (jit_rules_nr sealed) a b``),
 ("list_eq_rel", ``!w f g xs0 xs ys0 ys.
   LIST_REL (GVal w) xs0 xs ==> LIST_REL (GVal w) ys0 ys ==>
   (!a0 a b0 b. GVal w a0 a ==> GVal w b0 b ==> f a0 b0 = g a b) ==>
   buriKLValue$list_eq f xs0 ys0 = buriKLValue$list_eq g xs ys``),
 ("eq_lock", ``!sealed w h0 h. wf_world w ==>
   (!l0 l. MEM (l0,l) w ==> ?c0 c.
     oEL l0 h0 = SOME c0 /\ oEL l h = SOME c /\ LIST_REL (GVal w) c0 c) ==>
   !d a0 a b0 b. GVal w a0 a ==> GVal w b0 b ==>
   eq_depth_r (jit_rules_nr sealed) jit_profile h0 d a0 b0 =
   eq_depth_r (jit_rules_nr sealed) jit_profile h d a b``),
 ("pargs_cons", ``!scope a d. pargs scope (VCons a d) =
   (case buriKLParse$parse scope a of NONE => NONE | SOME e =>
     (case pargs scope d of NONE => NONE | SOME es => SOME (e::es)))``),
 ("pclauses_cons", ``!scope a d. pclauses scope (VCons a d) =
   (case a of VCons c (VCons b VNil) =>
     (case buriKLParse$parse scope c of NONE => NONE | SOME ec =>
       (case buriKLParse$parse scope b of NONE => NONE | SOME eb =>
         (case pclauses scope d of NONE => NONE | SOME cs => SOME ((ec,eb)::cs))))
    | _ => NONE)``),
("parse_cons_unfold", ``!scope h t. buriKLParse$parse scope (VCons h t) =
   (case h of VSym s =>
    if text_eqb s (buriKLParse$kw "lambda") then
      (case t of VCons (VSym x) (VCons b VNil) =>
         OPTION_MAP (ELam x) (buriKLParse$parse (x::scope) b) | _ => NONE)
    else if text_eqb s (buriKLParse$kw "let") then
      (case t of VCons (VSym x) (VCons a (VCons b VNil)) =>
         (case (buriKLParse$parse scope a,buriKLParse$parse (x::scope) b) of
            (SOME ea,SOME eb) => SOME (ELet x ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (buriKLParse$kw "if") then
      (case t of VCons c (VCons a (VCons b VNil)) =>
         (case (buriKLParse$parse scope c,buriKLParse$parse scope a,buriKLParse$parse scope b) of
            (SOME ec,SOME ea,SOME eb) => SOME (EIf ec ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (buriKLParse$kw "and") then
      (case t of VCons a (VCons b VNil) =>
         (case (buriKLParse$parse scope a,buriKLParse$parse scope b) of
            (SOME ea,SOME eb) => SOME (EAnd ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (buriKLParse$kw "or") then
      (case t of VCons a (VCons b VNil) =>
         (case (buriKLParse$parse scope a,buriKLParse$parse scope b) of
            (SOME ea,SOME eb) => SOME (EOr ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (buriKLParse$kw "cond") then OPTION_MAP ECond (pclauses scope t)
    else if text_eqb s (buriKLParse$kw "trap-error") then
      (case t of VCons a (VCons b VNil) =>
         (case (buriKLParse$parse scope a,buriKLParse$parse scope b) of
            (SOME ea,SOME eb) => SOME (ETrap ea eb) | _ => NONE)
       | _ => NONE)
    else if text_eqb s (buriKLParse$kw "defun") then
      (case t of VCons (VSym f) (VCons ps (VCons b VNil)) =>
         (case buriKLParse$symbols ps of SOME xs => OPTION_MAP (EDefun f xs) (buriKLParse$parse xs b)
          | NONE => NONE)
       | _ => NONE)
    else if text_eqb s (buriKLParse$kw "freeze") then
      (case t of VCons a VNil => OPTION_MAP EFreeze (buriKLParse$parse scope a) | _ => NONE)
    else if text_eqb s (buriKLParse$kw "type") then
      (case t of VCons a (VCons _ VNil) => OPTION_MAP EType (buriKLParse$parse scope a) | _ => NONE)
    else if buriKLParse$bound scope s then OPTION_MAP (EApp (EVar s)) (pargs scope t)
    else OPTION_MAP (ECall s) (pargs scope t)
    | _ => (case (buriKLParse$parse scope h,pargs scope t) of
              (SOME eh,SOME es) => SOME (EApp eh es) | _ => NONE))``),
 ("symbols_sk", ``!w v0 v. buriJitKTerm$GVal w v0 v ==>
   buriKLParse$symbols v0 = buriKLParse$symbols v``),
 ("pargs_sk", ``!w n.
   (!u0 u sc. vsize u0 <= n ==> buriJitKTerm$GVal w u0 u ==>
     buriKLParse$parse sc u0 = buriKLParse$parse sc u) ==>
   !t0 t sc. vsize t0 <= n ==> buriJitKTerm$GVal w t0 t ==> pargs sc t0 = pargs sc t``),
 ("pclauses_sk", ``!w n.
   (!u0 u sc. vsize u0 <= n ==> buriJitKTerm$GVal w u0 u ==>
     buriKLParse$parse sc u0 = buriKLParse$parse sc u) ==>
   !t0 t sc. vsize t0 <= n ==> buriJitKTerm$GVal w t0 t ==> pclauses sc t0 = pclauses sc t``),
 ("parse_sk_n", ``!w n v0 v sc. vsize v0 <= n ==> buriJitKTerm$GVal w v0 v ==>
   buriKLParse$parse sc v0 = buriKLParse$parse sc v``),
 ("parse_sk", ``!w v0 v sc. buriJitKTerm$GVal w v0 v ==>
   buriKLParse$parse sc v0 = buriKLParse$parse sc v``),
 ("VRel_shape", ``!sealed D k w v0 v. buriJitKTerm$VRel sealed D k w v0 v ==>
   shape sealed D k w v0 v``),
 ("VRel_num", ``!sealed D k w n. buriJitKTerm$VRel sealed D k w (VNum n) (VNum n)``),
("VRel_sym", “!sealed D k w x. VRel sealed D k w (VSym x) (VSym x)”),
 ("VRel_bool", “!sealed D k w b. VRel sealed D k w (VBool b) (VBool b)”),
 ("VRel_str", “!sealed D k w t. VRel sealed D k w (VStr t) (VStr t)”),
 ("VRel_nil", “!sealed D k w. VRel sealed D k w VNil VNil”),
 ("VRel_stream", “!sealed D k w x. VRel sealed D k w (VStream x) (VStream x)”),
 ("VRel_exn", “!sealed D k w x. VRel sealed D k w (VExn x) (VExn x)”),
 ("VRel_cons", “!sealed D k w a0 a d0 d.
    VRel sealed D k w a0 a ==> VRel sealed D k w d0 d ==>
    VRel sealed D k w (VCons a0 d0) (VCons a d)”),
 ("VRel_vec", “!sealed D k w l0 l. MEM (l0,l) w ==>
    VRel sealed D k w (VVec l0) (VVec l)”),
("str_other_jit", “jit_profile.str_other = jit_str_other”),
 ("prim_param_arith", “!sealed D k w p. MEM p fam_arith ==> prim_param sealed D k w p”),
 ("prim_param_data", “!sealed D k w p. MEM p fam_data ==> prim_param sealed D k w p”),
 ("prim_param_io", “!sealed D k w p. MEM p fam_io ==> prim_param sealed D k w p”),
 ("prim_param_error", “!sealed D k w p. MEM p fam_error ==> prim_param sealed D k w p”),
 ("absvectorp_param", “!sealed D k w. prim_param sealed D k w PAbsvectorP”),
 ("SRel_cells", “!sealed D k w s0 s l0 l.
    buriJitKTerm$SRel sealed D k w s0 s ==> MEM (l0,l) w ==>
    ?c0 c. oEL l0 s0.heap = SOME c0 /\ oEL l s.heap = SOME c /\
           LIST_REL (buriJitKTerm$VRel sealed D k w) c0 c”),
 ("Forall2_nth", “!(Q:'a -> 'b -> bool) l0 l n. LIST_REL Q l0 l ==>
    (case (oEL n l0, oEL n l) of
       (SOME a,SOME b) => Q a b | (NONE,NONE) => T | _ => F)”),
("lookup_rel", ``
 !sealed D k w x g0 g.
   LIST_REL (\p0 p. FST p0 = FST p /\ VRel sealed D k w (SND p0) (SND p)) g0 g ==>
   (case (buriKLValue$lookup x g0, buriKLValue$lookup x g) of
      (SOME a,SOME b) => VRel sealed D k w a b
    | (NONE,NONE) => T
    | _ => F)``),
("SRel_set", ``
 !sealed D k w s0 s x v0 v.
   SRel sealed D k w s0 s ==> VRel sealed D k w v0 v ==>
   SRel sealed D k w (s0 with gvals := (x,v0)::s0.gvals)
                     (s with gvals := (x,v)::s.gvals)``),
("nth_replace_eq", ``
 !n (x:'a) l. n < LENGTH l ==> oEL n (replace_nth n x l) = SOME x``),
("nth_replace_neq", ``
 !n m (x:'a) l. n <> m ==> oEL m (replace_nth n x l) = oEL m l``),
("Forall2_replace", ``
 !(Q:'a -> 'b -> bool) i x0 x c0 c. LIST_REL Q c0 c ==> Q x0 x ==>
   LIST_REL Q (replace_nth i x0 c0) (replace_nth i x c)``),
("Forall2_repeat", ``
 !(Q:'a -> 'b -> bool) a b n. Q a b ==>
   LIST_REL Q (REPLICATE n a) (REPLICATE n b)``),
("SRel_replace", ``
 !sealed D k w s0 s l0 l old0 old c0 c.
   SRel sealed D k w s0 s ==> MEM (l0,l) w ==>
   oEL l0 s0.heap = SOME old0 ==> oEL l s.heap = SOME old ==>
   LIST_REL (VRel sealed D k w) c0 c ==>
   SRel sealed D k w (s0 with heap := replace_nth l0 c0 s0.heap)
                     (s with heap := replace_nth l c s.heap)``),
("alloc_ok_jit", ``!h n. alloc_ok jit_profile h n = T``),
("VRel_fill",``!sealed D k w. buriJitKTerm$VRel sealed D k w
   jit_profile.absvector_fill jit_profile.absvector_fill``),
 ("wext_alloc",``!sealed D k w s0 s. buriJitKTerm$SRel sealed D k w s0 s ==>
   buriJitKTerm$wext w ((LENGTH s0.heap,LENGTH s.heap)::w)``),
 ("SRel_alloc",``!sealed D k w s0 s c0 c.
   buriJitKTerm$SRel sealed D k w s0 s ==>
   LIST_REL (buriJitKTerm$VRel sealed D k ((LENGTH s0.heap,LENGTH s.heap)::w)) c0 c ==>
   buriJitKTerm$SRel sealed D k ((LENGTH s0.heap,LENGTH s.heap)::w)
     (s0 with heap := s0.heap ++ [c0]) (s with heap := s.heap ++ [c])``),
 ("absvector_param",``!sealed D k w. prim_param sealed D k w PAbsvector``),
 ("address_set_param",``!sealed D k w. prim_param sealed D k w PAddressSet``),
 ("address_get_param",``!sealed D k w. prim_param sealed D k w PAddressGet``),
 ("prim_param_vector",``!sealed D k w p. MEM p fam_vector ==> prim_param sealed D k w p``),
 ("prim_param_globals",``!sealed D k w p. MEM p fam_globals ==> prim_param sealed D k w p``),
("dptr_din", ``!A v. dptr A v ==> buriJitEqBudgetStep$din A v``),
 ("closed_bridge", ``!h cs. closed_alloc h cs ==> buriJitEqBudgetStep$closed_in h cs``),
 ("din_vptrs", ``!A v. (!l. MEM l (vptrs v) ==> A l) ==> buriJitEqBudgetStep$din A v``),
 ("din_src", ``!sealed D k w v0 v. VRel sealed D k w v0 v ==>
   buriJitEqBudgetStep$din (\l. MEM l (MAP FST w)) v0``),
 ("din_tgt", ``!sealed D k w v0 v. VRel sealed D k w v0 v ==>
   buriJitEqBudgetStep$din (\l. MEM l (MAP SND w)) v``),
 ("kl_eq_rel_from", ``!sealed D. eq_budget_closed_statement (jit_rules_nr sealed) ==>
   !k w a0 a b0 b s0 s. VRel sealed D k w a0 a ==> VRel sealed D k w b0 b ==>
   SRel sealed D k w s0 s ==>
   kl_eq_r (jit_rules_nr sealed) jit_profile s0.heap a0 b0 =
   kl_eq_r (jit_rules_nr sealed) jit_profile s.heap a b``),
 ("prim_param_eq_from", ``!sealed D. eq_budget_closed_statement (jit_rules_nr sealed) ==>
   !k w p. MEM p fam_eq ==> prim_param sealed D k w p``),
 ("prim_param_eq", ``!sealed D k w p. MEM p fam_eq ==> prim_param sealed D k w p``),
("prim_param_eval_kl", ``!sealed D k w p. MEM p fam_eval ==>
    prim_param sealed D k w p``),
 ("prim_compat_table", ``!sealed D k w p. prim_param sealed D k w p``),
 ("port_compat_of", ``!sealed D (pp:num list -> (num # (profile -> value list -> store -> presult)) option).
    (!g n rule. pp g = SOME (n,rule) ==> rule_param sealed D rule) ==>
    !k w g n rule args0 args s0 s.
    pp g = SOME (n,rule) ==>
    LIST_REL (VRel sealed D k w) args0 args ==>
    SRel sealed D k w s0 s ==>
    PrimOutRel sealed D k w (rule jit_profile args0 s0) (rule jit_profile args s)``),
 ("port_param_jit", ``!sealed D g n rule.
    (jit_rules_nr sealed).port_prim g = SOME (n,rule) ==> rule_param sealed D rule``),
 ("prim_compat", ``!sealed D. prim_compat_statement sealed D``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) =
      (if List.exists (fn n => n = id) ["Forall2_nth","Forall2_replace","Forall2_repeat"] then 2
       else if id = "nth_replace_eq" orelse id = "nth_replace_neq" then 1 else 0)
 then print ("BURI_GOAL JitKTermPrim.JitKTermPrim." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKTermPrim.JitKTermPrim." goals;
val _ = export_theory();
