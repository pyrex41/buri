open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory;
val _ = new_theory "AnvilPacket";

(* Parse unsigned and signed decimal literals before calling Buri's KLambda parser. *)
Definition decimal_def:
  decimal (ds:num list) =
    FOLDL (λn d. 10*n+(d-48)) 0 ds
End

Definition numbers_def:
  (numbers (VCons a b) = VCons (numbers a) (numbers b)) ∧
  (numbers (VSym s) =
    case s of
      [] => VSym []
    | c::cs =>
        if c = 45 ∧ cs ≠ [] ∧ EVERY (λd. 48 ≤ d ∧ d ≤ 57) cs
        then VNum (NInt (-( &(decimal cs) )))
        else if EVERY (λd. 48 ≤ d ∧ d ≤ 57) (c::cs)
        then VNum (NInt (&(decimal (c::cs))))
        else VSym (c::cs)) ∧
  (numbers v = v)
End

Definition installDefs_def:
  (installDefs [] body = body) ∧
  (installDefs ((f,ps,e)::ds) body =
    ELet (t "installed") (EDefun f ps e) (installDefs ds body))
End

(* ShenOSKernel (klambda/sys.kl) append definition. *)
Definition sys_append_edefun_def:
  sys_append_edefun =
    EDefun (t "append") [t "V0"; t "V1"]
      (ECond [(call "=" [ENil; var "V0"], var "V1");
              (call "cons?" [var "V0"],
               call "cons" [call "hd" [var "V0"];
                            call "append" [call "tl" [var "V0"]; var "V1"]]);
              (EBool T, call "simple-error" [EStr (t "attempt to append a non-list")])])
End

Definition go_env_def:
  go_env fuel rho e w = run P0 respond quiet (λw. w) fuel
    <| ctl := Eval rho e; kont := []; mem := s0 |> w
End

Definition packetRun_def:
  packetRun fuel bytes v =
    OPTION_MAP (λds. go_env fuel [(t "ARG", v)]
      (ELet (t "sys") sys_append_edefun
        (installDefs ds (call "handle-frame" [var "ARG"]))) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

Definition fo_val_def:
  (fo_val (VNum (NInt _)) ⇔ T) ∧
  (fo_val (VSym _) ⇔ T) ∧
  (fo_val (VStr _) ⇔ T) ∧
  (fo_val (VBool _) ⇔ T) ∧
  (fo_val VNil ⇔ T) ∧
  (fo_val (VCons a b) ⇔ fo_val a ∧ fo_val b) ∧
  (fo_val _ ⇔ F)
End

Definition kl_list_def:
  (kl_list [] = VNil) ∧
  (kl_list (x::xs) = VCons x (kl_list xs))
End

Definition findDef_def:
  (findDef nm [] = NONE) ∧
  (findDef nm ((f,ps,e)::ds) =
    if f = of_string nm then SOME (f,ps,e) else findDef nm ds)
End

Definition parseDefForm_def:
  parseDefForm v =
    case buriKLParse$parse [] (numbers v) of
      SOME (EDefun f ps e) => SOME (f,ps,e)
    | _ => NONE
End

Definition parseHopList_def:
  (parseHopList VNil = SOME []) ∧
  (parseHopList (VCons (VCons (VSym p) (VCons (VSym _) (VCons a (VCons b VNil)))) rest) =
    if p = of_string "hop" then
      case (parseDefForm a, parseDefForm b, parseHopList rest) of
        (SOME da, SOME db, SOME hs) => SOME ((da,db)::hs)
      | _ => NONE
    else NONE) ∧
  (parseHopList _ = NONE)
End

Definition findTargetHops_def:
  (findTargetHops nm VNil = NONE) ∧
  (findTargetHops nm (VCons (VCons (VSym tg) (VCons (VSym fn) hops)) rest) =
    if tg = of_string "target" ∧ fn = of_string nm
    then parseHopList hops
    else findTargetHops nm rest) ∧
  (findTargetHops nm (VCons _ rest) = findTargetHops nm rest) ∧
  (findTargetHops _ _ = NONE)
End

Definition parseTargetHops_def:
  parseTargetHops nm bytes =
    case formsListN bytes of
      SOME (VCons (VCons (VSym hdr) targets) VNil) =>
        if hdr = of_string "cert-v1" then findTargetHops nm targets else NONE
    | _ => NONE
End

(* ------------------------------------------------------------------ *)
(* Tau-reachability infrastructure                                     *)
(* ------------------------------------------------------------------ *)

Inductive tau_reach:
  (∀c. tau_reach 0 c c) ∧
  (∀k c1 c2 c3. next P0 c1 = MTau c2 ∧ tau_reach k c2 c3 ⇒ tau_reach (SUC k) c1 c3)
End

Theorem tau_reach_trans:
  ∀k1 c1 c2. tau_reach k1 c1 c2 ⇒ ∀k2 c3. tau_reach k2 c2 c3 ⇒ tau_reach (k1 + k2) c1 c3
Proof
  Induct_on ‘tau_reach’ >> rpt strip_tac
  >- simp []
  >> rw [ADD_CLAUSES] >> irule (cj 2 tau_reach_rules) >> simp [] >> metis_tac []
QED

Theorem tau_reach_step:
  ∀c1 c2 c3. next P0 c1 = MTau c2 ⇒ (∃k. tau_reach k c2 c3) ⇒ ∃k. tau_reach k c1 c3
Proof
  rpt strip_tac >> qexists_tac ‘SUC k’ >> irule (cj 2 tau_reach_rules) >> simp [] >> metis_tac []
QED

Theorem tau_reach_refl_ex:
  ∃k. tau_reach k c c
Proof
  qexists_tac ‘0’ >> irule (cj 1 tau_reach_rules)
QED

Theorem tau_reach_eq_refl:
  ∀c1 c2. c1 = c2 ⇒ ∃k. tau_reach k c1 c2
Proof
  rpt strip_tac >> simp [tau_reach_refl_ex]
QED

Theorem tau_reach_trans_ex:
  ∀c1 c2 c3. (∃k. tau_reach k c1 c2) ⇒ (∃k. tau_reach k c2 c3) ⇒ ∃k. tau_reach k c1 c3
Proof
  rpt strip_tac >> metis_tac [tau_reach_trans]
QED

Theorem add_trace_nil:
  ∀v. add_trace [] v = v
Proof
  Cases >> simp [add_trace_def]
QED

Theorem tau_reach_run:
  ∀k c1 c2. tau_reach k c1 c2 ⇒
    ∀n w. run P0 respond quiet (λw. w) (k + n) c1 w =
          run P0 respond quiet (λw. w) n c2 w
Proof
  Induct_on ‘tau_reach’ >> rpt strip_tac
  >- simp []
  >> simp [ADD_CLAUSES]
  >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [run_def]))
  >> simp [cnext_def, quiet_def, trace_of_def, add_trace_nil]
QED

(* ------------------------------------------------------------------ *)
(* Equality reflexivity for first-order KLambda values                 *)
(* ------------------------------------------------------------------ *)

Theorem text_eqb_refl':
  ∀s. text_eqb s s = T
Proof
  Induct >> simp [text_eqb_def]
QED

Theorem fo_val_eq_go_refl:
  ∀v f. fo_val v ⇒ eq_go P0 [] f v v = SOME T
Proof
  Induct >> rpt strip_tac >> fs [fo_val_def]
  >- (Cases_on ‘k’ >> fs [fo_val_def, eq_go_def, num_cmp_def])
  >- simp [eq_go_def, text_eqb_refl']
  >- simp [eq_go_def]
  >- simp [eq_go_def, text_eqb_refl']
  >- simp [eq_go_def]
  >- simp [eq_go_def]
QED

Theorem fo_val_kl_eq_refl:
  ∀v. fo_val v ⇒ kl_eq P0 [] v v = SOME T
Proof
  rpt strip_tac >> simp [kl_eq_def, eq_depth_def, fo_val_eq_go_refl]
QED

Theorem kl_list_fo_val:
  ∀xs. EVERY fo_val xs ⇒ fo_val (kl_list xs)
Proof
  Induct >> simp [kl_list_def, fo_val_def]
QED

(* ------------------------------------------------------------------ *)
(* Concrete bundle parsing & store definitions                         *)
(* ------------------------------------------------------------------ *)

fun bytes path =
  let val f = BinIO.openIn path
  in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

val spec_parse_th = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN”;
val res_parse_th  = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN”;

val spec_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) spec_parse_th of
    SOME tm => tm
  | NONE => raise Fail "failed to parse spec.kl in AnvilPacketScript";

val res_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) res_parse_th of
    SOME tm => tm
  | NONE => raise Fail "failed to parse residual.kl in AnvilPacketScript";

Definition append_body_def:
  append_body =
    ECond [(call "=" [ENil; var "V0"], var "V1");
           (call "cons?" [var "V0"],
            call "cons" [call "hd" [var "V0"];
                         call "append" [call "tl" [var "V0"]; var "V1"]]);
           (EBool T, call "simple-error" [EStr (t "attempt to append a non-list")])]
End

Definition rev_body_def:
  rev_body =
    ECond [(call "=" [ENil; var "V0"], ENil);
           (call "cons?" [var "V0"],
            call "append" [call "rev" [call "tl" [var "V0"]];
                           call "cons" [call "hd" [var "V0"]; ENil]]);
           (EBool T, call "shen.f-error" [ESym (t "rev")])]
End

Definition hf_spec_body_def:
  hf_spec_body =
    ELet (t "V1") (call "rev" [call "rev" [var "V0"]])
      (EIf (call "=" [var "V1"; var "V0"])
           (call "hd" [var "V1"])
           (call "simple-error" [EStr (t "frame corrupted")]))
End

Definition s_spec_def:
  s_spec = install_fun (install_fun (install_fun s0
    (t "append") [t "V0"; t "V1"] append_body)
    (t "rev") [t "V0"] rev_body)
    (t "handle-frame") [t "V0"] hf_spec_body
End

Definition s_res_def:
  s_res = install_fun (install_fun s0
    (t "append") [t "V0"; t "V1"] append_body)
    (t "handle-frame") [t "V0"] (call "hd" [var "V0"])
End

(* Lookup facts on s_spec and s_res *)
Theorem s_spec_heap[simp]: s_spec.heap = []
Proof EVAL_TAC
QED

Theorem s_res_heap[simp]: s_res.heap = []
Proof EVAL_TAC
QED

Theorem lookup_append_spec: lookup (t "append") s_spec.gfuns = SOME (FUser [t "V0"; t "V1"] append_body)
Proof EVAL_TAC
QED

Theorem lookup_rev_spec: lookup (t "rev") s_spec.gfuns = SOME (FUser [t "V0"] rev_body)
Proof EVAL_TAC
QED

Theorem lookup_hf_spec: lookup (t "handle-frame") s_spec.gfuns = SOME (FUser [t "V0"] hf_spec_body)
Proof EVAL_TAC
QED

Theorem lookup_hf_res: lookup (t "handle-frame") s_res.gfuns = SOME (FUser [t "V0"] (call "hd" [var "V0"]))
Proof EVAL_TAC
QED

Theorem lookup_eq_spec: lookup (t "=") s_spec.gfuns = SOME (FPrim PEqual)
Proof EVAL_TAC
QED

Theorem lookup_consp_spec: lookup (t "cons?") s_spec.gfuns = SOME (FPrim PConsP)
Proof EVAL_TAC
QED

Theorem lookup_cons_spec: lookup (t "cons") s_spec.gfuns = SOME (FPrim PCons)
Proof EVAL_TAC
QED

Theorem lookup_hd_spec: lookup (t "hd") s_spec.gfuns = SOME (FPrim PHd)
Proof EVAL_TAC
QED

Theorem lookup_tl_spec: lookup (t "tl") s_spec.gfuns = SOME (FPrim PTl)
Proof EVAL_TAC
QED

Theorem lookup_hd_res: lookup (t "hd") s_res.gfuns = SOME (FPrim PHd)
Proof EVAL_TAC
QED

Theorem lookup_V0_pair:
  ∀v0 v1. lookup (t "V0") [(t "V0", v0); (t "V1", v1)] = SOME v0
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V1_pair:
  ∀v0 v1. lookup (t "V1") [(t "V0", v0); (t "V1", v1)] = SOME v1
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V0_single:
  ∀v0. lookup (t "V0") [(t "V0", v0)] = SOME v0
Proof
  gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V1_hf:
  ∀v1 v0. lookup (t "V1") [(t "V1", v1); (t "V0", v0)] = SOME v1
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V0_hf:
  ∀v1 v0. lookup (t "V0") [(t "V1", v1); (t "V0", v0)] = SOME v0
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

val step_ss =
  [next_def, eval_move_def, ret_move_def, throw_move_def,
   push_def, continue_with_def, pout_config_def, prim_move_def,
   call_named_def, prim_rule_def,
   rule_equal_def, rule_consp_def, rule_cons_def, rule_hd_def, rule_tl_def,
   ret_def, dom_def, P0_def,
   call_def, var_def,
   lookup_append_spec, lookup_rev_spec, lookup_hf_spec, lookup_hf_res,
   lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
   lookup_hd_spec, lookup_tl_spec, lookup_hd_res,
   lookup_V0_pair, lookup_V1_pair, lookup_V0_single,
   lookup_V1_hf, lookup_V0_hf,
   s_spec_heap, s_res_heap,
   prim_arity_def, eq_depth_def, kl_eq_def, eq_go_def, opaque_value_def,
   kl_list_def];

fun step_once_tac (asl, w) =
  let
    val (_, body) = dest_exists w
    val c1 = el 2 (snd (strip_comb body))
    val eq_as = map ASSUME (filter is_eq asl)
    val nxt_th = SIMP_CONV (srw_ss()) (step_ss @ eq_as) “next P0 ^c1”
    val rhs_tm = rhs (concl nxt_th)
    val (hd_tm, _) = strip_comb rhs_tm
    val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
  in
    MATCH_MP_TAC (MATCH_MP tau_reach_step nxt_th) (asl, w)
  end;

val tau_run = rpt step_once_tac;

fun trans_with_tac th (asl, w) =
  let
    val (_, body) = dest_exists w
    val c1 = el 2 (snd (strip_comb body))
    val (qvs, th_body) = strip_forall (concl th)
    val th' = SPEC_ALL th
    val (_, th_r) = dest_exists th_body
    val th_c1 = el 2 (snd (strip_comb th_r))
    val fixed = HOLset.difference (FVL [th_c1] empty_tmset, HOLset.fromList Term.compare qvs)
    val inst_th = INST_TY_TERM (match_terml [] fixed th_c1 c1) th'
  in
    HO_MATCH_MP_TAC (MATCH_MP tau_reach_trans_ex inst_th) (asl, w)
  end;

(* ------------------------------------------------------------------ *)
(* Universal tau_reach lemmas for append and rev in s_spec             *)
(* ------------------------------------------------------------------ *)

Theorem append_tau:
  ∀xs ys K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_list xs); (t "V1", kl_list ys)] append_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (kl_list (xs ++ ys)); kont := K; mem := s_spec|>
Proof
  Induct_on ‘xs’ >> rpt gen_tac
  >- (
    simp [append_body_def] >> tau_run >> simp [kl_list_def] >> irule tau_reach_refl_ex
  )
  >> (
    simp [append_body_def] >> tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    simp [kl_list_def] >> irule tau_reach_refl_ex
  )
QED

Theorem rev_tau:
  ∀xs K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_list xs)] rev_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (kl_list (REVERSE xs)); kont := K; mem := s_spec|>
Proof
  Induct_on ‘xs’ >> rpt gen_tac
  >- (
    simp [rev_body_def] >> tau_run >> simp [kl_list_def] >> irule tau_reach_refl_ex
  )
  >> (
    simp [rev_body_def, REVERSE_DEF] >> tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    ‘VCons h VNil = kl_list [h]’ by simp [kl_list_def] >>
    PURE_ASM_REWRITE_TAC [] >>
    trans_with_tac append_tau >>
    irule tau_reach_refl_ex
  )
QED

(* ------------------------------------------------------------------ *)
(* Installation and handle-frame evaluation lemmas                     *)
(* ------------------------------------------------------------------ *)

fun eval_step_once_tac (asl, w) =
  let
    val (_, body) = dest_exists w
    val c1 = el 2 (snd (strip_comb body))
    val nxt_th = EVAL “next P0 ^c1”
    val rhs_tm = rhs (concl nxt_th)
    val (hd_tm, _) = strip_comb rhs_tm
    val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
  in
    MATCH_MP_TAC (MATCH_MP tau_reach_step nxt_th) (asl, w)
  end;

fun repeat_n 0 _ = ALL_TAC
  | repeat_n n tac = tac >> repeat_n (n - 1) tac;

Theorem install_spec_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (ELet (t "sys") sys_append_edefun
          (installDefs ^spec_ds_tm (call "handle-frame" [var "ARG"])));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] hf_spec_body;
      kont := []; mem := s_spec|>
Proof
  gen_tac >>
  simp [sys_append_edefun_def, installDefs_def, call_def, var_def] >>
  repeat_n 12 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem install_res_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (ELet (t "sys") sys_append_edefun
          (installDefs ^res_ds_tm (call "handle-frame" [var "ARG"])));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] (call "hd" [var "V0"]);
      kont := []; mem := s_res|>
Proof
  gen_tac >>
  simp [sys_append_edefun_def, installDefs_def, call_def, var_def] >>
  repeat_n 9 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem handle_frame_spec_tau:
  ∀xs. EVERY fo_val xs ⇒
    ∃k. tau_reach k
      <|ctl := Eval [(t "V0", kl_list xs)] hf_spec_body;
        kont := []; mem := s_spec|>
      <|ctl := (case xs of [] => Throw (XPrim PHd) | h::_ => Ret h);
        kont := []; mem := s_spec|>
Proof
  rpt strip_tac >>
  simp [hf_spec_body_def] >> tau_run >>
  (* inner rev [kl_list xs] *)
  trans_with_tac rev_tau >>
  tau_run >>
  (* outer rev [kl_list (REVERSE xs)] *)
  trans_with_tac rev_tau >>
  (* REVERSE (REVERSE xs) = xs *)
  simp [REVERSE_REVERSE] >>
  tau_run >>
  (* (= (kl_list xs) (kl_list xs)) = SOME T *)
  Cases_on ‘xs’ >> fs [kl_list_def, fo_val_def]
  >- (tau_run >> irule tau_reach_refl_ex)
  >> (
    ‘fo_val (VCons h (kl_list t'))’ by simp [fo_val_def, kl_list_fo_val] >>
    ‘kl_eq P0 [] (VCons h (kl_list t')) (VCons h (kl_list t')) = SOME T’ by
      simp [fo_val_kl_eq_refl] >>
    irule tau_reach_step >> qexists_tac ‘<|ctl := Ret (VBool T);
      kont := [KIf (ECall (t "hd") [EVar (t "V1")])
                   (ECall (t "simple-error") [EStr (t "frame corrupted")])
                   [(t "V1", VCons h (kl_list t')); (t "V0", VCons h (kl_list t'))]];
      mem := s_spec|>’ >>
    simp [next_def, ret_move_def, call_named_def, lookup_eq_spec, prim_arity_def,
          prim_move_def, prim_rule_def, rule_equal_def, s_spec_heap,
          ret_def, pout_config_def, continue_with_def] >>
    tau_run >> irule tau_reach_refl_ex
  )
QED

Theorem handle_frame_res_tau:
  ∀xs. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_list xs)] (call "hd" [var "V0"]);
      kont := []; mem := s_res|>
    <|ctl := (case xs of [] => Throw (XPrim PHd) | h::_ => Ret h);
      kont := []; mem := s_res|>
Proof
  gen_tac >> tau_run >>
  Cases_on ‘xs’ >> simp [kl_list_def] >> tau_run >> irule tau_reach_refl_ex
QED

(* ------------------------------------------------------------------ *)
(* Main universal theorem                                              *)
(* ------------------------------------------------------------------ *)

Theorem anvil_packet_handle_frame:
  ∀xs. EVERY fo_val xs ⇒
    ∃k_s k_r.
      packetRun k_s ^spec (kl_list xs) =
        SOME (VDone [] (case xs of [] => Error (XPrim PHd) | h::_ => Normal h)) ∧
      packetRun k_r ^res (kl_list xs) = packetRun k_s ^spec (kl_list xs)
Proof
  rpt strip_tac >>
  simp [packetRun_def, spec_parse_th, res_parse_th, go_env_def] >>
  ‘∃k_s. tau_reach k_s
     <|ctl := Eval [(t "ARG", kl_list xs)]
         (ELet (t "sys") sys_append_edefun
           (installDefs ^spec_ds_tm (call "handle-frame" [var "ARG"])));
       kont := []; mem := s0|>
     <|ctl := (case xs of [] => Throw (XPrim PHd) | h::_ => Ret h);
       kont := []; mem := s_spec|>’ by
    (trans_with_tac install_spec_tau >> irule handle_frame_spec_tau >> simp []) >>
  ‘∃k_r. tau_reach k_r
     <|ctl := Eval [(t "ARG", kl_list xs)]
         (ELet (t "sys") sys_append_edefun
           (installDefs ^res_ds_tm (call "handle-frame" [var "ARG"])));
       kont := []; mem := s0|>
     <|ctl := (case xs of [] => Throw (XPrim PHd) | h::_ => Ret h);
       kont := []; mem := s_res|>’ by
    (trans_with_tac install_res_tau >> irule handle_frame_res_tau) >>
  qexistsl_tac [‘k_s’, ‘k_r’] >>
  qpat_x_assum ‘tau_reach k_s _ _’ (mp_tac o Q.SPECL [‘0’, ‘w0’] o MATCH_MP tau_reach_run) >>
  qpat_x_assum ‘tau_reach k_r _ _’ (mp_tac o Q.SPECL [‘0’, ‘w0’] o MATCH_MP tau_reach_run) >>
  simp [] >> rpt strip_tac >>
  Cases_on ‘xs’ >> simp [] >> ONCE_REWRITE_TAC [run_def] >> simp [next_def]
QED

(* ------------------------------------------------------------------ *)
(* Optional cert.kl 1-hop sc chain endpoint verification               *)
(* ------------------------------------------------------------------ *)

val _ =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let
      val certBytes = bytes "cert.kl"
      val hopsOkTh = prove(
        “∃d_s d_r.
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "handle-frame") = SOME d_s ∧
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "handle-frame") = SOME d_r ∧
           parseTargetHops "handle-frame" ^certBytes = SOME [(d_s, d_r)]”,
        EVAL_TAC >> simp [])
      val _ = save_thm ("anvil_packet_hops_ok", hopsOkTh)
    in () end
  else ();

val _ = export_theory();
