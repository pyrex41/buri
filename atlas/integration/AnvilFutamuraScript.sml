open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib;
val _ = new_theory "AnvilFutamura";

Definition futRun_def:
  futRun fnName fuel bytes v =
    OPTION_MAP (λds. go_env fuel [(t "ARG", v)]
      (installDefs ds (call fnName [var "ARG"])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

(* ------------------------------------------------------------------ *)
(* Concrete bundle parsing & dynamic helper extraction                 *)
(* ------------------------------------------------------------------ *)

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

val spec_parse_th = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN”;
val res_parse_th  = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN”;

val spec_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) spec_parse_th of
    SOME tm => tm
  | NONE => raise Fail "failed to parse spec.kl in AnvilFutamuraScript";

val res_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) res_parse_th of
    SOME tm => tm
  | NONE => raise Fail "failed to parse residual.kl in AnvilFutamuraScript";

(* Dynamically extract the gensymmed loop helper name from residual.kl. *)
val res_defs = fst (listSyntax.dest_list res_ds_tm);
fun def_name_tm d = fst (pairSyntax.dest_pair d);
fun def_name_str d =
  String.implode (map (Char.chr o numSyntax.int_of_term)
                      (fst (listSyntax.dest_list (def_name_tm d))));
val loop_helper_tm =
  case List.find (fn d =>
        let val s = def_name_str d
        in s <> "fast-pipeline" andalso s <> "run-loop" end) res_defs of
    SOME d => def_name_tm d
  | NONE => raise Fail "failed to find specialized loop helper in residual.kl";

Definition scale_add_body_def:
  scale_add_body =
    ECond [
      (call "=" [ENum (NInt 0); var "V0"], var "V1");
      (EBool T, call "+" [var "V0"; var "V1"])
    ]
End

Definition lookup_body_def:
  lookup_body =
    ECond [
      (EAnd (call "cons?" [var "V1"])
            (EAnd (call "cons?" [call "hd" [var "V1"]])
                  (EAnd (call "cons?" [call "tl" [call "hd" [var "V1"]]])
                        (EAnd (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "V1"]]]])
                              (call "=" [var "V0"; call "hd" [call "hd" [var "V1"]]])))),
       call "hd" [call "tl" [call "hd" [var "V1"]]]);
      (call "cons?" [var "V1"],
       call "lookup" [var "V0"; call "tl" [var "V1"]]);
      (call "=" [ENil; var "V1"],
       ENum (NInt 0));
      (EBool T, call "shen.f-error" [ESym (t "lookup")])
    ]
End

Definition run_prog_body_def:
  run_prog_body =
    ECond [
      (call "=" [ENil; var "V0"], var "V1");
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "cons?" [call "hd" [var "V0"]])
                  (EAnd (call "=" [ESym (t "add-const"); call "hd" [call "hd" [var "V0"]]])
                        (EAnd (call "cons?" [call "tl" [call "hd" [var "V0"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "V0"]]]])))),
       call "run-prog" [call "tl" [var "V0"];
                        call "scale-add" [call "hd" [call "tl" [call "hd" [var "V0"]]]; var "V1"];
                        var "V2"]);
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "cons?" [call "hd" [var "V0"]])
                  (EAnd (call "=" [ESym (t "add-var"); call "hd" [call "hd" [var "V0"]]])
                        (EAnd (call "cons?" [call "tl" [call "hd" [var "V0"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "V0"]]]])))),
       call "run-prog" [call "tl" [var "V0"];
                        call "+" [call "lookup" [call "hd" [call "tl" [call "hd" [var "V0"]]]; var "V2"]; var "V1"];
                        var "V2"]);
      (EBool T, call "shen.f-error" [ESym (t "run-prog")])
    ]
End

Definition fast_pipeline_spec_body_def:
  fast_pipeline_spec_body =
    call "run-prog" [
      call "cons" [call "cons" [ESym (t "add-const"); call "cons" [ENum (NInt 0); ENil]];
      call "cons" [call "cons" [ESym (t "add-var"); call "cons" [ESym (t "price"); ENil]];
      call "cons" [call "cons" [ESym (t "add-const"); call "cons" [ENum (NInt 5); ENil]];
      ENil]]];
      ENum (NInt 0);
      call "cons" [call "cons" [ESym (t "tax"); call "cons" [ENum (NInt 2); ENil]];
      call "cons" [call "cons" [ESym (t "price"); call "cons" [var "V0"; ENil]];
      ENil]]
    ]
End

Definition exec_loop_body_def:
  exec_loop_body =
    ECond [
      (call "=" [ENil; var "V0"], var "V1");
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "cons?" [call "hd" [var "V0"]])
                  (EAnd (call "=" [ESym (t "add"); call "hd" [call "hd" [var "V0"]]])
                        (EAnd (call "cons?" [call "tl" [call "hd" [var "V0"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "V0"]]]])))),
       call "exec-loop" [call "tl" [var "V0"];
                         call "+" [var "V1"; call "hd" [call "tl" [call "hd" [var "V0"]]]];
                         var "V2"]);
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "cons?" [call "hd" [var "V0"]])
                  (EAnd (call "=" [ESym (t "repeat"); call "hd" [call "hd" [var "V0"]]])
                        (EAnd (call "cons?" [call "tl" [call "hd" [var "V0"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "V0"]]]])))),
       EIf (call "=" [var "V2"; ENum (NInt 0)])
           (call "exec-loop" [call "tl" [var "V0"]; var "V1"; ENum (NInt 0)])
           (call "exec-loop" [var "V0";
                              call "+" [var "V1"; call "hd" [call "tl" [call "hd" [var "V0"]]]];
                              call "-" [var "V2"; ENum (NInt 1)]]));
      (EBool T, call "shen.f-error" [ESym (t "exec-loop")])
    ]
End

Definition run_loop_spec_body_def:
  run_loop_spec_body =
    call "exec-loop" [
      call "cons" [call "cons" [ESym (t "add"); call "cons" [ENum (NInt 10); ENil]];
      call "cons" [call "cons" [ESym (t "repeat"); call "cons" [ENum (NInt 3); ENil]];
      call "cons" [call "cons" [ESym (t "add"); call "cons" [ENum (NInt 2); ENil]];
      ENil]]];
      ENum (NInt 0);
      var "V0"
    ]
End

Definition fast_pipeline_res_body_def:
  fast_pipeline_res_body =
    ELet (t "V1") (call "+" [var "V0"; ENum (NInt 0)])
         (call "+" [ENum (NInt 5); var "V1"])
End

Definition loop_helper_body_def:
  loop_helper_body =
    EIf (call "=" [var "V0"; ENum (NInt 0)])
        (call "+" [var "V1"; ENum (NInt 2)])
        (ECall ^loop_helper_tm
          [call "-" [var "V0"; ENum (NInt 1)];
           call "+" [var "V1"; ENum (NInt 3)]])
End

Definition run_loop_res_body_def:
  run_loop_res_body =
    EIf (call "=" [var "V0"; ENum (NInt 0)])
        (ENum (NInt 12))
        (ECall ^loop_helper_tm
          [call "-" [var "V0"; ENum (NInt 1)];
           ENum (NInt 13)])
End

Definition s_spec_def:
  s_spec = install_fun (install_fun (install_fun (install_fun (install_fun (install_fun s0
    (t "scale-add") [t "V0"; t "V1"] scale_add_body)
    (t "lookup") [t "V0"; t "V1"] lookup_body)
    (t "run-prog") [t "V0"; t "V1"; t "V2"] run_prog_body)
    (t "fast-pipeline") [t "V0"] fast_pipeline_spec_body)
    (t "exec-loop") [t "V0"; t "V1"; t "V2"] exec_loop_body)
    (t "run-loop") [t "V0"] run_loop_spec_body
End

Definition s_res_def:
  s_res = install_fun (install_fun (install_fun s0
    (t "fast-pipeline") [t "V0"] fast_pipeline_res_body)
    ^loop_helper_tm [t "V0"; t "V1"] loop_helper_body)
    (t "run-loop") [t "V0"] run_loop_res_body
End

Theorem s_spec_heap[simp]: s_spec.heap = []
Proof EVAL_TAC
QED

Theorem s_res_heap[simp]: s_res.heap = []
Proof EVAL_TAC
QED

Theorem lookup_scale_add_spec: lookup (t "scale-add") s_spec.gfuns = SOME (FUser [t "V0"; t "V1"] scale_add_body)
Proof EVAL_TAC
QED

Theorem lookup_lookup_spec: lookup (t "lookup") s_spec.gfuns = SOME (FUser [t "V0"; t "V1"] lookup_body)
Proof EVAL_TAC
QED

Theorem lookup_run_prog_spec: lookup (t "run-prog") s_spec.gfuns = SOME (FUser [t "V0"; t "V1"; t "V2"] run_prog_body)
Proof EVAL_TAC
QED

Theorem lookup_fast_pipeline_spec: lookup (t "fast-pipeline") s_spec.gfuns = SOME (FUser [t "V0"] fast_pipeline_spec_body)
Proof EVAL_TAC
QED

Theorem lookup_exec_loop_spec: lookup (t "exec-loop") s_spec.gfuns = SOME (FUser [t "V0"; t "V1"; t "V2"] exec_loop_body)
Proof EVAL_TAC
QED

Theorem lookup_run_loop_spec: lookup (t "run-loop") s_spec.gfuns = SOME (FUser [t "V0"] run_loop_spec_body)
Proof EVAL_TAC
QED

Theorem lookup_fast_pipeline_res: lookup (t "fast-pipeline") s_res.gfuns = SOME (FUser [t "V0"] fast_pipeline_res_body)
Proof EVAL_TAC
QED

Theorem lookup_loop_helper_res: lookup ^loop_helper_tm s_res.gfuns = SOME (FUser [t "V0"; t "V1"] loop_helper_body)
Proof EVAL_TAC
QED

Theorem lookup_run_loop_res: lookup (t "run-loop") s_res.gfuns = SOME (FUser [t "V0"] run_loop_res_body)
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

Theorem lookup_add_spec: lookup (t "+") s_spec.gfuns = SOME (FPrim PAdd)
Proof EVAL_TAC
QED

Theorem lookup_sub_spec: lookup (t "-") s_spec.gfuns = SOME (FPrim PSub)
Proof EVAL_TAC
QED

Theorem lookup_eq_res: lookup (t "=") s_res.gfuns = SOME (FPrim PEqual)
Proof EVAL_TAC
QED

Theorem lookup_add_res: lookup (t "+") s_res.gfuns = SOME (FPrim PAdd)
Proof EVAL_TAC
QED

Theorem lookup_sub_res: lookup (t "-") s_res.gfuns = SOME (FPrim PSub)
Proof EVAL_TAC
QED

(* Installation lemmas run before fast compset deletes s_spec / s_res. *)
Theorem install_spec_fp_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (installDefs ^spec_ds_tm (call "fast-pipeline" [var "ARG"]));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] fast_pipeline_spec_body;
      kont := []; mem := s_spec|>
Proof
  gen_tac >>
  simp [installDefs_def, call_def, var_def] >>
  repeat_n 21 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem install_res_fp_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (installDefs ^res_ds_tm (call "fast-pipeline" [var "ARG"]));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] fast_pipeline_res_body;
      kont := []; mem := s_res|>
Proof
  gen_tac >>
  simp [installDefs_def, call_def, var_def] >>
  repeat_n 12 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem install_spec_rl_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (installDefs ^spec_ds_tm (call "run-loop" [var "ARG"]));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] run_loop_spec_body;
      kont := []; mem := s_spec|>
Proof
  gen_tac >>
  simp [installDefs_def, call_def, var_def] >>
  repeat_n 21 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem install_res_rl_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (installDefs ^res_ds_tm (call "run-loop" [var "ARG"]));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] run_loop_res_body;
      kont := []; mem := s_res|>
Proof
  gen_tac >>
  simp [installDefs_def, call_def, var_def] >>
  repeat_n 12 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

val {tau_run, trans_with_tac, ...} = mk_eval_step_tac {
  del_consts =
    [“scale_add_body”, “lookup_body”, “run_prog_body”,
     “fast_pipeline_spec_body”, “exec_loop_body”, “run_loop_spec_body”,
     “fast_pipeline_res_body”, “loop_helper_body”, “run_loop_res_body”,
     “s_spec”, “s_res”],
  heap_thms = [s_spec_heap, s_res_heap],
  lookup_thms =
    [lookup_scale_add_spec, lookup_lookup_spec, lookup_run_prog_spec,
     lookup_fast_pipeline_spec, lookup_exec_loop_spec, lookup_run_loop_spec,
     lookup_fast_pipeline_res, lookup_loop_helper_res, lookup_run_loop_res,
     lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
     lookup_hd_spec, lookup_tl_spec, lookup_add_spec, lookup_sub_spec,
     lookup_eq_res, lookup_add_res, lookup_sub_res]
};

(* ------------------------------------------------------------------ *)
(* Target 1: fast-pipeline                                             *)
(* ------------------------------------------------------------------ *)

Theorem scale_add_0_tau:
  ∀v K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt 0)); (t "V1", v)] scale_add_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret v; kont := K; mem := s_spec|>
Proof
  rpt gen_tac >> simp [scale_add_body_def] >> tau_run >> irule tau_reach_refl_ex
QED

Theorem scale_add_5_tau:
  ∀x K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt 5)); (t "V1", VNum (NInt x))] scale_add_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (VNum (NInt (5 + x))); kont := K; mem := s_spec|>
Proof
  rpt gen_tac >> simp [scale_add_body_def] >> tau_run >> irule tau_reach_refl_ex
QED

Theorem lookup_price_tau:
  ∀x K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VSym (t "price"));
                   (t "V1", VCons (VCons (VSym (t "tax")) (VCons (VNum (NInt 2)) VNil))
                                  (VCons (VCons (VSym (t "price")) (VCons (VNum (NInt x)) VNil)) VNil))]
        lookup_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (VNum (NInt x)); kont := K; mem := s_spec|>
Proof
  rpt gen_tac >> simp [lookup_body_def] >> tau_run >>
  simp [lookup_body_def] >> tau_run >> irule tau_reach_refl_ex
QED

Theorem fast_pipeline_spec_tau:
  ∀x. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt x))] fast_pipeline_spec_body;
      kont := []; mem := s_spec|>
    <|ctl := Ret (VNum (NInt (x + 5))); kont := []; mem := s_spec|>
Proof
  gen_tac >>
  simp [fast_pipeline_spec_body_def] >> tau_run >>
  simp [run_prog_body_def] >> tau_run >>
  trans_with_tac scale_add_0_tau >> tau_run >>
  simp [run_prog_body_def] >> tau_run >>
  trans_with_tac lookup_price_tau >> tau_run >>
  simp [run_prog_body_def] >> tau_run >>
  trans_with_tac scale_add_5_tau >> tau_run >>
  simp [run_prog_body_def] >> tau_run >>
  ‘5 + (x + 0) = x + 5’ by intLib.ARITH_TAC >>
  simp [INT_ADD_COMM, INT_ADD_RID, INT_ADD_LID] >> irule tau_reach_refl_ex
QED

Theorem fast_pipeline_res_tau:
  ∀x. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt x))] fast_pipeline_res_body;
      kont := []; mem := s_res|>
    <|ctl := Ret (VNum (NInt (x + 5))); kont := []; mem := s_res|>
Proof
  gen_tac >>
  simp [fast_pipeline_res_body_def] >>
  tau_run >>
  simp [INT_ADD_COMM, INT_ADD_RID, INT_ADD_LID] >> irule tau_reach_refl_ex
QED

Theorem anvil_futamura_fast_pipeline:
  ∀x. ∃k_s k_r.
    futRun "fast-pipeline" k_s ^spec (VNum (NInt x)) =
      SOME (VDone [] (Normal (VNum (NInt (x + 5))))) ∧
    futRun "fast-pipeline" k_r ^res (VNum (NInt x)) =
      futRun "fast-pipeline" k_s ^spec (VNum (NInt x))
Proof
  gen_tac >>
  simp [futRun_def, spec_parse_th, res_parse_th, go_env_def] >>
  ‘∃k_s. tau_reach k_s
     <|ctl := Eval [(t "ARG", VNum (NInt x))]
         (installDefs ^spec_ds_tm (call "fast-pipeline" [var "ARG"]));
       kont := []; mem := s0|>
     <|ctl := Ret (VNum (NInt (x + 5))); kont := []; mem := s_spec|>’ by
    (trans_with_tac install_spec_fp_tau >> irule fast_pipeline_spec_tau) >>
  ‘∃k_r. tau_reach k_r
     <|ctl := Eval [(t "ARG", VNum (NInt x))]
         (installDefs ^res_ds_tm (call "fast-pipeline" [var "ARG"]));
       kont := []; mem := s0|>
     <|ctl := Ret (VNum (NInt (x + 5))); kont := []; mem := s_res|>’ by
    (trans_with_tac install_res_fp_tau >> irule fast_pipeline_res_tau) >>
  qexistsl_tac [‘k_s’, ‘k_r’] >>
  qpat_x_assum ‘tau_reach k_s _ _’ (mp_tac o Q.SPECL [‘0’, ‘w0’] o MATCH_MP tau_reach_run) >>
  qpat_x_assum ‘tau_reach k_r _ _’ (mp_tac o Q.SPECL [‘0’, ‘w0’] o MATCH_MP tau_reach_run) >>
  simp [] >> rpt strip_tac >>
  ONCE_REWRITE_TAC [run_def] >> simp [next_def]
QED

(* ------------------------------------------------------------------ *)
(* Target 2: run-loop                                                  *)
(* ------------------------------------------------------------------ *)

Definition loop_tail_val_def:
  loop_tail_val =
    VCons (VCons (VSym (t "repeat")) (VCons (VNum (NInt 3)) VNil))
          (VCons (VCons (VSym (t "add")) (VCons (VNum (NInt 2)) VNil)) VNil)
End
val loop_tail_val_eq_eval = GSYM (EVAL “loop_tail_val”);
val _ = computeLib.del_consts [“loop_tail_val”];

Theorem exec_loop_spec_tau:
  ∀n acc K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", loop_tail_val); (t "V1", VNum (NInt acc)); (t "V2", VNum (NInt (&n)))]
        exec_loop_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (VNum (NInt (acc + 2 + 3 * &n))); kont := K; mem := s_spec|>
Proof
  Induct_on ‘n’ >> rpt gen_tac
  >- (
    simp [exec_loop_body_def, loop_tail_val_def] >> tau_run >>
    simp [exec_loop_body_def] >> tau_run >>
    simp [exec_loop_body_def] >> tau_run >>
    irule tau_reach_refl_ex
  )
  >> (
    simp [exec_loop_body_def, loop_tail_val_def] >> tau_run >>
    ‘&(SUC n) - 1 = &n’ by intLib.ARITH_TAC >>
    pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
    PURE_REWRITE_TAC [loop_tail_val_eq_eval] >>
    first_x_assum trans_with_tac >>
    irule tau_reach_eq_refl >> simp [] >> intLib.ARITH_TAC
  )
QED

Theorem loop_helper_res_tau:
  ∀n acc K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt (&n))); (t "V1", VNum (NInt acc))]
        loop_helper_body;
      kont := K; mem := s_res|>
    <|ctl := Ret (VNum (NInt (acc + 2 + 3 * &n))); kont := K; mem := s_res|>
Proof
  Induct_on ‘n’ >> rpt gen_tac
  >- (
    simp [loop_helper_body_def] >> tau_run >> irule tau_reach_refl_ex
  )
  >> (
    simp [loop_helper_body_def] >> tau_run >>
    ‘&(SUC n) - 1 = &n’ by intLib.ARITH_TAC >>
    pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
    first_x_assum trans_with_tac >>
    irule tau_reach_eq_refl >> simp [] >> intLib.ARITH_TAC
  )
QED

Theorem run_loop_spec_tau:
  ∀n. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt (&n)))] run_loop_spec_body;
      kont := []; mem := s_spec|>
    <|ctl := Ret (VNum (NInt (12 + 3 * &n))); kont := []; mem := s_spec|>
Proof
  gen_tac >>
  simp [run_loop_spec_body_def] >> tau_run >>
  ONCE_REWRITE_TAC [exec_loop_body_def] >> tau_run >>
  PURE_REWRITE_TAC [loop_tail_val_eq_eval] >>
  trans_with_tac exec_loop_spec_tau >>
  irule tau_reach_eq_refl >> simp [] >> intLib.ARITH_TAC
QED

Theorem run_loop_res_tau:
  ∀n. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", VNum (NInt (&n)))] run_loop_res_body;
      kont := []; mem := s_res|>
    <|ctl := Ret (VNum (NInt (12 + 3 * &n))); kont := []; mem := s_res|>
Proof
  Cases_on ‘n’
  >- (
    simp [run_loop_res_body_def] >> tau_run >> irule tau_reach_refl_ex
  )
  >> (
    simp [run_loop_res_body_def] >> tau_run >>
    ‘&(SUC n') - 1 = &n'’ by intLib.ARITH_TAC >>
    pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
    trans_with_tac loop_helper_res_tau >>
    irule tau_reach_eq_refl >> simp [] >> intLib.ARITH_TAC
  )
QED

Theorem anvil_futamura_run_loop:
  ∀n. ∃k_s k_r.
    futRun "run-loop" k_s ^spec (VNum (NInt (&n))) =
      SOME (VDone [] (Normal (VNum (NInt (12 + 3 * &n))))) ∧
    futRun "run-loop" k_r ^res (VNum (NInt (&n))) =
      futRun "run-loop" k_s ^spec (VNum (NInt (&n)))
Proof
  gen_tac >>
  simp [futRun_def, spec_parse_th, res_parse_th, go_env_def] >>
  ‘∃k_s. tau_reach k_s
     <|ctl := Eval [(t "ARG", VNum (NInt (&n)))]
         (installDefs ^spec_ds_tm (call "run-loop" [var "ARG"]));
       kont := []; mem := s0|>
     <|ctl := Ret (VNum (NInt (12 + 3 * &n))); kont := []; mem := s_spec|>’ by
    (trans_with_tac install_spec_rl_tau >> irule run_loop_spec_tau) >>
  ‘∃k_r. tau_reach k_r
     <|ctl := Eval [(t "ARG", VNum (NInt (&n)))]
         (installDefs ^res_ds_tm (call "run-loop" [var "ARG"]));
       kont := []; mem := s0|>
     <|ctl := Ret (VNum (NInt (12 + 3 * &n))); kont := []; mem := s_res|>’ by
    (trans_with_tac install_res_rl_tau >> irule run_loop_res_tau) >>
  qexistsl_tac [‘k_s’, ‘k_r’] >>
  qpat_x_assum ‘tau_reach k_s _ _’ (mp_tac o Q.SPECL [‘0’, ‘w0’] o MATCH_MP tau_reach_run) >>
  qpat_x_assum ‘tau_reach k_r _ _’ (mp_tac o Q.SPECL [‘0’, ‘w0’] o MATCH_MP tau_reach_run) >>
  simp [] >> rpt strip_tac >>
  ONCE_REWRITE_TAC [run_def] >> simp [next_def]
QED

(* ------------------------------------------------------------------ *)
(* Optional cert.kl 1-hop sc chain endpoint verification               *)
(* ------------------------------------------------------------------ *)

val _ =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let
      val certBytes = bytes "cert.kl"
      val hopsOkTh = prove(
        “∃fp_s fp_r rl_s rl_r.
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "fast-pipeline") = SOME fp_s ∧
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "fast-pipeline") = SOME fp_r ∧
           parseTargetHops "fast-pipeline" ^certBytes = SOME [(fp_s, fp_r)] ∧
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "run-loop") = SOME rl_s ∧
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "run-loop") = SOME rl_r ∧
           parseTargetHops "run-loop" ^certBytes = SOME [(rl_s, rl_r)]”,
        EVAL_TAC >> simp [])
      val _ = save_thm ("anvil_futamura_hops_ok", hopsOkTh)
    in () end
  else ();

val _ = export_theory();
