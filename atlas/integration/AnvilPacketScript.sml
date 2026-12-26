open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib;
val _ = new_theory "AnvilPacket";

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

Definition packetRun_def:
  packetRun fuel bytes v =
    OPTION_MAP (λds. go_env fuel [(t "ARG", v)]
      (ELet (t "sys") sys_append_edefun
        (installDefs ds (call "handle-frame" [var "ARG"]))) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

(* ------------------------------------------------------------------ *)
(* Concrete bundle parsing & store definitions                         *)
(* ------------------------------------------------------------------ *)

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

(* Installation lemmas run before fast compset deletes s_spec / s_res. *)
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

val {tau_run, trans_with_tac, ...} = mk_eval_step_tac {
  del_consts = [“append_body”, “rev_body”, “hf_spec_body”, “s_spec”, “s_res”],
  heap_thms = [s_spec_heap, s_res_heap],
  lookup_thms =
    [lookup_append_spec, lookup_rev_spec, lookup_hf_spec, lookup_hf_res,
     lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
     lookup_hd_spec, lookup_tl_spec, lookup_hd_res]
};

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
    irule tau_reach_eq_refl >> simp [REV_REVERSE_LEM]
  )
QED

(* ------------------------------------------------------------------ *)
(* Handle-frame evaluation lemmas                                      *)
(* ------------------------------------------------------------------ *)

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
  simp [REV_REVERSE_LEM, REVERSE_REVERSE] >>
  tau_run >>
  (* (= (kl_list xs) (kl_list xs)) = SOME T *)
  Cases_on ‘xs’ >> fs [kl_list_def, fo_val_def]
  >- (tau_run >> irule tau_reach_refl_ex)
  >> (
    ‘fo_val (VCons h (kl_list t'))’ by simp [fo_val_def, kl_list_fo_val] >>
    ‘kl_eq P0 [] (VCons h (kl_list t')) (VCons h (kl_list t')) = SOME T’ by
      simp [fo_val_kl_eq_refl] >>
    irule tau_reach_step >>
    simp [next_def, ret_move_def, call_named_def,
          PURE_REWRITE_RULE [EVAL “t "="”] lookup_eq_spec,
          prim_arity_def, prim_move_def, prim_rule_def, rule_equal_def,
          s_spec_heap, ret_def, pout_config_def, continue_with_def] >>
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
