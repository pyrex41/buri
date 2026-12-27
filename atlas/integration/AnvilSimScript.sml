open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib;

val _ = new_theory "AnvilSim";

(* ================================================================== *)
(* Generic Fuel-Clocked Simulation Infrastructure                      *)
(* ================================================================== *)

Theorem tau_reach_step_pos:
  ∀c1 c2 c3.
    next P0 c1 = MTau c2 ⇒
    (∃k. tau_reach k c2 c3) ⇒
    ∃k. 0 < k ∧ tau_reach k c1 c3
Proof
  rpt strip_tac >> qexists_tac ‘SUC k’ >> simp [] >>
  irule (cj 2 tau_reach_rules) >> simp []
QED

Theorem tau_reach_step_num:
  ∀k c1 c2 c3.
    next P0 c1 = MTau c2 ⇒
    tau_reach k c2 c3 ⇒
    tau_reach (k + 1) c1 c3
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM ADD1] >>
  irule (cj 2 tau_reach_rules) >> metis_tac []
QED

Theorem tau_reach_run_inv:
  ∀k c1 c2.
    tau_reach k c1 c2 ⇒
    ∀n w r.
      run P0 respond quiet (λw. w) n c1 w = VDone [] r ⇒
      k ≤ n ∧ run P0 respond quiet (λw. w) (n - k) c2 w = VDone [] r
Proof
  Induct_on ‘tau_reach’ >> simp [] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘n’
  >- (ONCE_REWRITE_TAC [run_def] >> simp [])
  >> (CONV_TAC (LAND_CONV (LAND_CONV (ONCE_REWRITE_CONV [run_def]))) >>
      simp [cnext_def, quiet_def, trace_of_def, add_trace_nil] >>
      metis_tac [])
QED

Theorem tau_reach_final_run:
  ∀k c1 c2 r fuel w.
    tau_reach k c1 c2 ∧ next P0 c2 = MFinal r ∧ k ≤ fuel ⇒
    run P0 respond quiet (λw. w) fuel c1 w = VDone [] r
Proof
  rpt strip_tac >>
  ‘∃n. fuel = k + n’ by (qexists_tac ‘fuel - k’ >> decide_tac) >>
  PURE_ONCE_ASM_REWRITE_TAC [] >>
  dxrule_then (fn th => REWRITE_TAC [th]) tau_reach_run >>
  ONCE_REWRITE_TAC [run_def] >> simp []
QED

Theorem tau_reach_run_done_det:
  ∀k c1 c2 r n w r'.
    tau_reach k c1 c2 ∧ next P0 c2 = MFinal r ∧
    run P0 respond quiet (λw. w) n c1 w = VDone [] r' ⇒
    r' = r
Proof
  rpt strip_tac >>
  drule_then (drule_then strip_assume_tac) tau_reach_run_inv >>
  qpat_x_assum ‘run _ _ _ _ (n - k) _ _ = _’ mp_tac >>
  ONCE_REWRITE_TAC [run_def] >> simp []
QED

Theorem tau_reach_det_final:
  ∀k1 k2 c c1 c2 r1 r2.
    tau_reach k1 c c1 ∧ next P0 c1 = MFinal r1 ∧
    tau_reach k2 c c2 ∧ next P0 c2 = MFinal r2 ⇒
    r1 = r2
Proof
  rpt strip_tac >>
  ‘run P0 respond quiet (λw. w) k1 c w0 = VDone [] r1’ by
    (irule tau_reach_final_run >> qexistsl_tac [‘c1’, ‘k1’] >> simp []) >>
  metis_tac [tau_reach_run_done_det]
QED

(* ------------------------------------------------------------------ *)
(* Simulation predicates                                               *)
(* ------------------------------------------------------------------ *)

(* Strict two-disjunct simulation relation for folded loops. *)
Definition is_tau_sim_def:
  is_tau_sim (R : config -> config -> bool) ⇔
    ∀c_s c_r. R c_s c_r ⇒
      (∃r. next P0 c_s = MFinal r ∧ next P0 c_r = MFinal r) ∨
      (∃k_s k_r c_s' c_r'.
         0 < k_s ∧ 0 < k_r ∧
         tau_reach k_s c_s c_s' ∧ tau_reach k_r c_r c_r' ∧
         R c_s' c_r')
End

(* Extended simulation allowing direct multi-step tau termination in the base case. *)
Definition is_tau_sim_ext_def:
  is_tau_sim_ext (R : config -> config -> bool) ⇔
    ∀c_s c_r. R c_s c_r ⇒
      (∃k_s k_r c_fs c_fr r.
         tau_reach k_s c_s c_fs ∧ tau_reach k_r c_r c_fr ∧
         next P0 c_fs = MFinal r ∧ next P0 c_fr = MFinal r) ∨
      (∃k_s k_r c_s' c_r'.
         0 < k_s ∧ 0 < k_r ∧
         tau_reach k_s c_s c_s' ∧ tau_reach k_r c_r c_r' ∧
         R c_s' c_r')
End

Theorem is_tau_sim_sym:
  ∀R. is_tau_sim R ⇒ is_tau_sim (λa b. R b a)
Proof
  simp [is_tau_sim_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> metis_tac []
QED

Theorem is_tau_sim_ext_sym:
  ∀R. is_tau_sim_ext R ⇒ is_tau_sim_ext (λa b. R b a)
Proof
  simp [is_tau_sim_ext_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> metis_tac []
QED

Theorem is_tau_sim_imp_ext:
  ∀R. is_tau_sim R ⇒ is_tau_sim_ext R
Proof
  simp [is_tau_sim_def, is_tau_sim_ext_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac
  >- (disj1_tac >> qexistsl_tac [‘0’, ‘0’, ‘c_s’, ‘c_r’, ‘r’] >>
      simp [cj 1 tau_reach_rules])
  >> disj2_tac >> metis_tac []
QED

(* ------------------------------------------------------------------ *)
(* Universal fuel-clocked simulation theorems                          *)
(* ------------------------------------------------------------------ *)

Theorem tau_sim_ext_forward_w:
  ∀R. is_tau_sim_ext R ⇒
    ∀n_s c_s c_r w r.
      R c_s c_r ∧ run P0 respond quiet (λw. w) n_s c_s w = VDone [] r ⇒
      ∃n_r. run P0 respond quiet (λw. w) n_r c_r w = VDone [] r
Proof
  gen_tac >> strip_tac >>
  completeInduct_on ‘n_s’ >> rpt strip_tac >>
  fs [is_tau_sim_ext_def] >>
  first_x_assum drule >> strip_tac
  >- (
    ‘r = r'’ by metis_tac [tau_reach_run_done_det] >>
    qexists_tac ‘k_r’ >>
    irule tau_reach_final_run >>
    qexistsl_tac [‘c_fr’, ‘k_r’] >> simp []
  )
  >> (
    drule_then (drule_then strip_assume_tac) tau_reach_run_inv >>
    ‘n_s - k_s < n_s’ by decide_tac >>
    first_x_assum drule >> disch_then (drule_then drule) >>
    strip_tac >>
    qexists_tac ‘k_r + n_r’ >>
    dxrule_then (fn th => REWRITE_TAC [th]) tau_reach_run >>
    simp []
  )
QED

Theorem tau_sim_forward:
  ∀R. is_tau_sim R ⇒
    ∀n_s c_s c_r r.
      R c_s c_r ∧ run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r ⇒
      ∃n_r. run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r
Proof
  rpt strip_tac >>
  imp_res_tac is_tau_sim_imp_ext >>
  metis_tac [tau_sim_ext_forward_w]
QED

Theorem tau_sim_backward:
  ∀R. is_tau_sim R ⇒
    ∀n_r c_s c_r r.
      R c_s c_r ∧ run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r ⇒
      ∃n_s. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r
Proof
  rpt strip_tac >>
  imp_res_tac is_tau_sim_sym >>
  drule_then (mp_tac o Q.SPECL [‘n_r’, ‘c_r’, ‘c_s’, ‘r’]) tau_sim_forward >>
  simp []
QED

Theorem tau_sim_equiv:
  ∀R. is_tau_sim R ⇒
    (∀n_s c_s c_r r.
       R c_s c_r ∧ run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r ⇒
       ∃n_r. run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r) ∧
    (∀n_r c_s c_r r.
       R c_s c_r ∧ run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r ⇒
       ∃n_s. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r)
Proof
  metis_tac [tau_sim_forward, tau_sim_backward]
QED

Theorem tau_sim_iff:
  ∀R c_s c_r r.
    is_tau_sim R ∧ R c_s c_r ⇒
    ((∃n_s. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r) ⇔
     (∃n_r. run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r))
Proof
  metis_tac [tau_sim_equiv]
QED

Theorem tau_sim_ext_equiv:
  ∀R. is_tau_sim_ext R ⇒
    (∀n_s c_s c_r r.
       R c_s c_r ∧ run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r ⇒
       ∃n_r. run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r) ∧
    (∀n_r c_s c_r r.
       R c_s c_r ∧ run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r ⇒
       ∃n_s. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r)
Proof
  rpt strip_tac
  >- metis_tac [tau_sim_ext_forward_w]
  >> (
    imp_res_tac is_tau_sim_ext_sym >>
    drule_then (mp_tac o Q.SPECL [‘n_r’, ‘c_r’, ‘c_s’, ‘w0’, ‘r’]) tau_sim_ext_forward_w >>
    simp []
  )
QED

Theorem tau_sim_det_equiv:
  ∀R c_s c_r k_s c_f r.
    is_tau_sim R ∧ R c_s c_r ∧
    tau_reach k_s c_s c_f ∧ next P0 c_f = MFinal r ⇒
    ∃n_r.
      run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r ∧
      (∀n_s r'. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r' ⇒ r' = r) ∧
      (∀n_r' r'. run P0 respond quiet (λw. w) n_r' c_r w0 = VDone [] r' ⇒ r' = r)
Proof
  rpt strip_tac >>
  ‘run P0 respond quiet (λw. w) k_s c_s w0 = VDone [] r’ by
    (irule tau_reach_final_run >> qexistsl_tac [‘c_f’, ‘k_s’] >> simp []) >>
  ‘∃n_r. run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r’ by
    metis_tac [tau_sim_forward] >>
  qexists_tac ‘n_r’ >> simp [] >> rpt strip_tac
  >- metis_tac [tau_reach_run_done_det]
  >> (
    ‘∃n_s. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r'’ by
      metis_tac [tau_sim_backward] >>
    metis_tac [tau_reach_run_done_det]
  )
QED

Theorem tau_sim_ext_det_equiv:
  ∀R c_s c_r k_s c_f r.
    is_tau_sim_ext R ∧ R c_s c_r ∧
    tau_reach k_s c_s c_f ∧ next P0 c_f = MFinal r ⇒
    ∃n_r.
      run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r ∧
      (∀n_s r'. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r' ⇒ r' = r) ∧
      (∀n_r' r'. run P0 respond quiet (λw. w) n_r' c_r w0 = VDone [] r' ⇒ r' = r)
Proof
  rpt strip_tac >>
  ‘run P0 respond quiet (λw. w) k_s c_s w0 = VDone [] r’ by
    (irule tau_reach_final_run >> qexistsl_tac [‘c_f’, ‘k_s’] >> simp []) >>
  ‘∃n_r. run P0 respond quiet (λw. w) n_r c_r w0 = VDone [] r’ by
    metis_tac [tau_sim_ext_equiv] >>
  qexists_tac ‘n_r’ >> simp [] >> rpt strip_tac
  >- metis_tac [tau_reach_run_done_det]
  >> (
    ‘∃n_s. run P0 respond quiet (λw. w) n_s c_s w0 = VDone [] r'’ by
      metis_tac [tau_sim_ext_equiv] >>
    metis_tac [tau_reach_run_done_det]
  )
QED

(* ================================================================== *)
(* Concrete End-to-End Looping DSL Simulation via tau_sim_equiv        *)
(*                                                                     *)
(* Source DSL: (run-vm acc n) runs                                     *)
(*   (vm-loop [(add 2) (loop 5) (add 3)] acc n)                        *)
(* Residual specialized program: (run-vm acc n) runs                   *)
(*   (vm-loop_spec n (+ acc 2))                                        *)
(* where                                                               *)
(*   (vm-loop_spec n acc) =                                            *)
(*     (if (= n 0) (+ acc 3) (vm-loop_spec (- n 1) (+ acc 5)))         *)
(*                                                                     *)
(* Proved purely via tau_sim_equiv + one-step tau_reach preservation!  *)
(* ================================================================== *)

Definition vm_loop_body_def:
  vm_loop_body =
    ECond [
      (call "=" [ENil; var "prog"], var "acc");
      (EAnd (call "cons?" [var "prog"])
            (EAnd (call "cons?" [call "hd" [var "prog"]])
                  (EAnd (call "=" [ESym (t "add"); call "hd" [call "hd" [var "prog"]]])
                        (EAnd (call "cons?" [call "tl" [call "hd" [var "prog"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "prog"]]]])))),
       call "vm-loop" [call "tl" [var "prog"];
                       call "+" [var "acc"; call "hd" [call "tl" [call "hd" [var "prog"]]]];
                       var "n"]);
      (EAnd (call "cons?" [var "prog"])
            (EAnd (call "cons?" [call "hd" [var "prog"]])
                  (EAnd (call "=" [ESym (t "loop"); call "hd" [call "hd" [var "prog"]]])
                        (EAnd (call "cons?" [call "tl" [call "hd" [var "prog"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "hd" [var "prog"]]]])))),
       EIf (call "=" [var "n"; ENum (NInt 0)])
           (call "vm-loop" [call "tl" [var "prog"]; var "acc"; ENum (NInt 0)])
           (call "vm-loop" [var "prog";
                            call "+" [var "acc"; call "hd" [call "tl" [call "hd" [var "prog"]]]];
                            call "-" [var "n"; ENum (NInt 1)]]));
      (EBool T, call "shen.f-error" [ESym (t "vm-loop")])
    ]
End

Definition run_vm_spec_body_def:
  run_vm_spec_body =
    call "vm-loop" [
      call "cons" [call "cons" [ESym (t "add"); call "cons" [ENum (NInt 2); ENil]];
      call "cons" [call "cons" [ESym (t "loop"); call "cons" [ENum (NInt 5); ENil]];
      call "cons" [call "cons" [ESym (t "add"); call "cons" [ENum (NInt 3); ENil]];
      ENil]]];
      var "acc";
      var "n"
    ]
End

Definition vm_loop_spec_body_def:
  vm_loop_spec_body =
    EIf (call "=" [var "n"; ENum (NInt 0)])
        (call "+" [var "acc"; ENum (NInt 3)])
        (call "vm-loop_spec" [call "-" [var "n"; ENum (NInt 1)];
                              call "+" [var "acc"; ENum (NInt 5)]])
End

Definition run_vm_res_body_def:
  run_vm_res_body =
    call "vm-loop_spec" [var "n"; call "+" [var "acc"; ENum (NInt 2)]]
End

Definition vm_spec_defs_def:
  vm_spec_defs =
    [(t "vm-loop", [t "prog"; t "acc"; t "n"], vm_loop_body);
     (t "run-vm",  [t "acc"; t "n"],           run_vm_spec_body)]
End

Definition vm_res_defs_def:
  vm_res_defs =
    [(t "vm-loop_spec", [t "n"; t "acc"], vm_loop_spec_body);
     (t "run-vm",       [t "acc"; t "n"], run_vm_res_body)]
End

Definition vm_loop_tail_def:
  vm_loop_tail =
    VCons (VCons (VSym (t "loop")) (VCons (VNum (NInt 5)) VNil))
          (VCons (VCons (VSym (t "add"))  (VCons (VNum (NInt 3)) VNil)) VNil)
End

(* Pre-installed stores as opaque constants to keep computeLib stepping fast. *)
Definition vm_spec_mem_def:
  vm_spec_mem = install_fun (install_fun s0 (t "vm-loop") [t "prog"; t "acc"; t "n"] vm_loop_body)
                            (t "run-vm") [t "acc"; t "n"] run_vm_spec_body
End

Definition vm_res_mem_def:
  vm_res_mem = install_fun (install_fun s0 (t "vm-loop_spec") [t "n"; t "acc"] vm_loop_spec_body)
                           (t "run-vm") [t "acc"; t "n"] run_vm_res_body
End

val _ = computeLib.del_consts [“vm_loop_body”, “vm_loop_spec_body”];

val vm_spec_heap_th =
  (PURE_ONCE_REWRITE_CONV [vm_spec_mem_def] THENC computeLib.EVAL_CONV) “vm_spec_mem.heap”;
val vm_res_heap_th =
  (PURE_ONCE_REWRITE_CONV [vm_res_mem_def] THENC computeLib.EVAL_CONV) “vm_res_mem.heap”;

val vm_lookup_names =
  ["vm-loop", "run-vm", "vm-loop_spec", "=", "+", "-", "cons", "cons?", "hd", "tl"];

fun mk_lookup_th mem_def mem_tm nm =
  let val nm_tm = stringSyntax.fromMLstring nm in
    (PURE_ONCE_REWRITE_CONV [mem_def] THENC computeLib.EVAL_CONV)
      “lookup (t ^nm_tm) (^mem_tm).gfuns”
  end;

val vm_lookup_ths =
  map (mk_lookup_th vm_spec_mem_def “vm_spec_mem”) vm_lookup_names @
  map (mk_lookup_th vm_res_mem_def  “vm_res_mem”)  vm_lookup_names;

val vm_loop_tail_eq_eval = GSYM (EVAL “vm_loop_tail”);

val {init = vm_init, tau_run = vm_tau_run, step_once_tac = vm_step_once_tac, ...} =
  mk_eval_step_tac {
    del_consts  = [“vm_spec_mem”, “vm_res_mem”, “vm_loop_tail”],
    heap_thms   = [vm_spec_heap_th, vm_res_heap_th],
    lookup_thms = vm_lookup_ths
  };

(* Expand a body definition only inside the ctl field of start configuration c1. *)
fun ctl_of_config_conv conv tm =
  if type_of tm = “:control” then conv tm
  else if is_comb tm then
    (if type_of (rand tm) = “:control” then RAND_CONV conv tm
     else (RATOR_CONV (ctl_of_config_conv conv) ORELSEC RAND_CONV (ctl_of_config_conv conv)) tm)
  else NO_CONV tm;

fun expand_c1_tac def_th =
  CONV_TAC (BINDER_CONV (RAND_CONV (RATOR_CONV (RAND_CONV
    (ctl_of_config_conv (ONCE_REWRITE_CONV [def_th]))))));

fun vm_step_once_pos_tac (asl, w) =
  let
    val _ = vm_init ()
    val (_, body) = dest_exists w
    val (_, reach_tm) = dest_conj body
    val c1 = el 2 (snd (strip_comb reach_tm))
    val nxt_th = computeLib.EVAL_CONV “next P0 ^c1”
    val rhs_tm = rhs (concl nxt_th)
    val (hd_tm, _) = strip_comb rhs_tm
    val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
  in
    MATCH_MP_TAC (MATCH_MP tau_reach_step_pos nxt_th) (asl, w)
  end;

(* Simulation relation linking specialized loop state and base Ret/Ret states. *)
Definition vm_sim_R_def:
  vm_sim_R c_s c_r ⇔
    (∃n acc.
       c_s = <| ctl := Eval [(t "prog", vm_loop_tail);
                             (t "acc",  VNum (NInt acc));
                             (t "n",    VNum (NInt (&n)))] vm_loop_body;
                kont := []; mem := vm_spec_mem |> ∧
       c_r = <| ctl := Eval [(t "n",   VNum (NInt (&n)));
                             (t "acc", VNum (NInt acc))] vm_loop_spec_body;
                kont := []; mem := vm_res_mem |>) ∨
    (∃v.
       c_s = <| ctl := Ret v; kont := []; mem := vm_spec_mem |> ∧
       c_r = <| ctl := Ret v; kont := []; mem := vm_res_mem |>)
End

(* Helper lemmas for positive-step tau_reach on source and residual loops. *)
(* Expand a body definition only inside the ctl field of start configuration c1 of ∃k. tau_reach k c1 c2. *)
fun expand_c1_ex_tac def_th =
  CONV_TAC (BINDER_CONV (RATOR_CONV (RAND_CONV
    (ctl_of_config_conv (ONCE_REWRITE_CONV [def_th])))));

Theorem vm_spec_step_zero:
  ∀acc. ∃k. 0 < k ∧ tau_reach k
    <| ctl := Eval [(t "prog", vm_loop_tail);
                    (t "acc",  VNum (NInt acc));
                    (t "n",    VNum (NInt 0))] vm_loop_body;
       kont := []; mem := vm_spec_mem |>
    <| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_spec_mem |>
Proof
  gen_tac >>
  expand_c1_tac vm_loop_body_def >>
  expand_c1_tac vm_loop_tail_def >>
  vm_step_once_pos_tac >> vm_tau_run >>
  expand_c1_ex_tac vm_loop_body_def >> vm_tau_run >>
  expand_c1_ex_tac vm_loop_body_def >> vm_tau_run >>
  ‘3 + acc = acc + 3’ by intLib.ARITH_TAC >>
  simp [] >> irule tau_reach_refl_ex
QED

Theorem vm_res_step_zero:
  ∀acc. ∃k. 0 < k ∧ tau_reach k
    <| ctl := Eval [(t "n",   VNum (NInt 0));
                    (t "acc", VNum (NInt acc))] vm_loop_spec_body;
       kont := []; mem := vm_res_mem |>
    <| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_res_mem |>
Proof
  gen_tac >>
  expand_c1_tac vm_loop_spec_body_def >>
  vm_step_once_pos_tac >> vm_tau_run >>
  ‘3 + acc = acc + 3’ by intLib.ARITH_TAC >>
  simp [] >> irule tau_reach_refl_ex
QED

Theorem vm_spec_step_suc:
  ∀n acc. ∃k. 0 < k ∧ tau_reach k
    <| ctl := Eval [(t "prog", vm_loop_tail);
                    (t "acc",  VNum (NInt acc));
                    (t "n",    VNum (NInt (&(SUC n))))] vm_loop_body;
       kont := []; mem := vm_spec_mem |>
    <| ctl := Eval [(t "prog", vm_loop_tail);
                    (t "acc",  VNum (NInt (acc + 5)));
                    (t "n",    VNum (NInt (&n)))] vm_loop_body;
       kont := []; mem := vm_spec_mem |>
Proof
  rpt gen_tac >>
  expand_c1_tac vm_loop_body_def >>
  expand_c1_tac vm_loop_tail_def >>
  vm_step_once_pos_tac >> vm_tau_run >>
  irule tau_reach_eq_refl >>
  simp [vm_loop_tail_def] >>
  CONV_TAC eval_t_conv >>
  simp [] >> intLib.ARITH_TAC
QED

Theorem vm_res_step_suc:
  ∀n acc. ∃k. 0 < k ∧ tau_reach k
    <| ctl := Eval [(t "n",   VNum (NInt (&(SUC n))));
                    (t "acc", VNum (NInt acc))] vm_loop_spec_body;
       kont := []; mem := vm_res_mem |>
    <| ctl := Eval [(t "n",   VNum (NInt (&n)));
                    (t "acc", VNum (NInt (acc + 5)))] vm_loop_spec_body;
       kont := []; mem := vm_res_mem |>
Proof
  rpt gen_tac >>
  expand_c1_tac vm_loop_spec_body_def >>
  vm_step_once_pos_tac >> vm_tau_run >>
  irule tau_reach_eq_refl >>
  CONV_TAC eval_t_conv >>
  simp [] >> intLib.ARITH_TAC
QED

(* Verify vm_sim_R satisfies the universal simulation predicate is_tau_sim. *)
Theorem vm_sim_is_tau_sim:
  is_tau_sim vm_sim_R
Proof
  simp [is_tau_sim_def, vm_sim_R_def] >> rpt strip_tac >> rw []
  >- (
    disj2_tac >> Cases_on ‘n’
    >- (
      ‘∃k_s. 0 < k_s ∧ tau_reach k_s
         <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt acc)); (t "n", VNum (NInt 0))] vm_loop_body;
            kont := []; mem := vm_spec_mem |>
         <| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_spec_mem |>’ by
        irule vm_spec_step_zero >>
      ‘∃k_r. 0 < k_r ∧ tau_reach k_r
         <| ctl := Eval [(t "n", VNum (NInt 0)); (t "acc", VNum (NInt acc))] vm_loop_spec_body;
            kont := []; mem := vm_res_mem |>
         <| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_res_mem |>’ by
        irule vm_res_step_zero >>
      qexistsl_tac [‘k_s’, ‘k_r’,
                    ‘<| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_spec_mem |>’,
                    ‘<| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_res_mem |>’] >>
      simp [] >> disj2_tac >> qexists_tac ‘VNum (NInt (acc + 3))’ >> simp []
    )
    >> (
      ‘∃k_s. 0 < k_s ∧ tau_reach k_s
         <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt acc)); (t "n", VNum (NInt (&(SUC n'))))] vm_loop_body;
            kont := []; mem := vm_spec_mem |>
         <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt (acc + 5))); (t "n", VNum (NInt (&n')))] vm_loop_body;
            kont := []; mem := vm_spec_mem |>’ by
        irule vm_spec_step_suc >>
      ‘∃k_r. 0 < k_r ∧ tau_reach k_r
         <| ctl := Eval [(t "n", VNum (NInt (&(SUC n')))); (t "acc", VNum (NInt acc))] vm_loop_spec_body;
            kont := []; mem := vm_res_mem |>
         <| ctl := Eval [(t "n", VNum (NInt (&n'))); (t "acc", VNum (NInt (acc + 5)))] vm_loop_spec_body;
            kont := []; mem := vm_res_mem |>’ by
        irule vm_res_step_suc >>
      qexistsl_tac [‘k_s’, ‘k_r’,
                    ‘<| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt (acc + 5))); (t "n", VNum (NInt (&n')))] vm_loop_body;
                        kont := []; mem := vm_spec_mem |>’,
                    ‘<| ctl := Eval [(t "n", VNum (NInt (&n'))); (t "acc", VNum (NInt (acc + 5)))] vm_loop_spec_body;
                        kont := []; mem := vm_res_mem |>’] >>
      simp [] >> disj1_tac >> qexistsl_tac [‘n'’, ‘acc + 5’] >> simp []
    )
  )
  >> (
    disj1_tac >> qexists_tac ‘Normal v’ >> simp [next_def]
  )
QED

val vm_spec_mem_eq =
  (PURE_ONCE_REWRITE_CONV [vm_spec_mem_def] THENC
   REWRITE_CONV [install_fun_def, s0_def] THENC
   computeLib.EVAL_CONV) “vm_spec_mem”;
val vm_res_mem_eq =
  (PURE_ONCE_REWRITE_CONV [vm_res_mem_def] THENC
   REWRITE_CONV [install_fun_def, s0_def] THENC
   computeLib.EVAL_CONV) “vm_res_mem”;

(* Entry prefixes installing both programs and advancing to vm_sim_R-related states. *)
Theorem vm_spec_entry_tau:
  ∀acc n. ∃k. tau_reach k
    <| ctl := Eval [] (installDefs vm_spec_defs (call "run-vm" [example_int acc; example_int (&n)]));
       kont := []; mem := s0 |>
    <| ctl := Eval [(t "prog", vm_loop_tail);
                    (t "acc",  VNum (NInt (acc + 2)));
                    (t "n",    VNum (NInt (&n)))] vm_loop_body;
       kont := []; mem := vm_spec_mem |>
Proof
  rpt gen_tac >>
  REWRITE_TAC [vm_spec_defs_def, installDefs_def] >>
  vm_tau_run >>
  simp [run_vm_spec_body_def] >> vm_tau_run >>
  expand_c1_ex_tac vm_loop_body_def >> vm_tau_run >>
  irule tau_reach_eq_refl >>
  simp [vm_loop_tail_def, vm_spec_mem_eq] >>
  CONV_TAC eval_t_conv >>
  simp [run_vm_spec_body_def] >> intLib.ARITH_TAC
QED

Theorem vm_res_entry_tau:
  ∀acc n. ∃k. tau_reach k
    <| ctl := Eval [] (installDefs vm_res_defs (call "run-vm" [example_int acc; example_int (&n)]));
       kont := []; mem := s0 |>
    <| ctl := Eval [(t "n",   VNum (NInt (&n)));
                    (t "acc", VNum (NInt (acc + 2)))] vm_loop_spec_body;
       kont := []; mem := vm_res_mem |>
Proof
  rpt gen_tac >>
  REWRITE_TAC [vm_res_defs_def, installDefs_def] >>
  vm_tau_run >>
  simp [run_vm_res_body_def] >> vm_tau_run >>
  irule tau_reach_eq_refl >>
  simp [vm_res_mem_eq] >>
  CONV_TAC eval_t_conv >>
  simp [run_vm_res_body_def] >> intLib.ARITH_TAC
QED

(* Reachability of exact final value for the source loop (used for det corollary). *)
Theorem vm_spec_loop_final:
  ∀n acc. ∃k c_f.
    tau_reach k
      <| ctl := Eval [(t "prog", vm_loop_tail);
                      (t "acc",  VNum (NInt acc));
                      (t "n",    VNum (NInt (&n)))] vm_loop_body;
         kont := []; mem := vm_spec_mem |> c_f ∧
    next P0 c_f = MFinal (Normal (VNum (NInt (acc + 3 + 5 * &n))))
Proof
  Induct_on ‘n’ >> gen_tac
  >- (
    mp_tac (Q.SPEC ‘acc’ vm_spec_step_zero) >> strip_tac >>
    qexistsl_tac [‘k’, ‘<| ctl := Ret (VNum (NInt (acc + 3))); kont := []; mem := vm_spec_mem |>’] >>
    simp [next_def]
  )
  >> (
    mp_tac (Q.SPECL [‘n’, ‘acc’] vm_spec_step_suc) >> strip_tac >>
    first_x_assum (qspec_then ‘acc + 5’ strip_assume_tac) >>
    ‘acc + 5 + 3 + 5 * &n = acc + 3 + 5 * &(SUC n)’ by intLib.ARITH_TAC >>
    qexistsl_tac [‘k + k'’, ‘c_f’] >>
    conj_tac
    >- metis_tac [tau_reach_trans]
    >> fs []
  )
QED

(* End-to-end equivalence of vm-loop and vm-loop_spec via tau_sim_equiv! *)
Theorem vm_loop_sim_equiv:
  ∀acc n.
    (∀n_s r.
       run P0 respond quiet (λw. w) n_s
         <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt acc)); (t "n", VNum (NInt (&n)))] vm_loop_body;
            kont := []; mem := vm_spec_mem |> w0 = VDone [] r ⇒
       ∃n_r.
         run P0 respond quiet (λw. w) n_r
           <| ctl := Eval [(t "n", VNum (NInt (&n))); (t "acc", VNum (NInt acc))] vm_loop_spec_body;
              kont := []; mem := vm_res_mem |> w0 = VDone [] r) ∧
    (∀n_r r.
       run P0 respond quiet (λw. w) n_r
         <| ctl := Eval [(t "n", VNum (NInt (&n))); (t "acc", VNum (NInt acc))] vm_loop_spec_body;
            kont := []; mem := vm_res_mem |> w0 = VDone [] r ⇒
       ∃n_s.
         run P0 respond quiet (λw. w) n_s
           <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt acc)); (t "n", VNum (NInt (&n)))] vm_loop_body;
              kont := []; mem := vm_spec_mem |> w0 = VDone [] r)
Proof
  rpt gen_tac >>
  ‘vm_sim_R
     <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt acc)); (t "n", VNum (NInt (&n)))] vm_loop_body;
        kont := []; mem := vm_spec_mem |>
     <| ctl := Eval [(t "n", VNum (NInt (&n))); (t "acc", VNum (NInt acc))] vm_loop_spec_body;
        kont := []; mem := vm_res_mem |>’ by
    (simp [vm_sim_R_def] >> disj1_tac >> qexistsl_tac [‘n’, ‘acc’] >> simp []) >>
  mp_tac (MATCH_MP tau_sim_equiv vm_sim_is_tau_sim) >>
  metis_tac []
QED

Theorem vm_loop_end_to_end:
  ∀acc n. ∃n_s n_r.
    go n_s (installDefs vm_spec_defs (call "run-vm" [example_int acc; example_int (&n)])) w0 =
      VDone [] (Normal (VNum (NInt (acc + 5 + 5 * &n)))) ∧
    go n_r (installDefs vm_res_defs (call "run-vm" [example_int acc; example_int (&n)])) w0 =
      go n_s (installDefs vm_spec_defs (call "run-vm" [example_int acc; example_int (&n)])) w0
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [‘acc’, ‘n’] vm_spec_entry_tau) >> strip_tac >>
  mp_tac (Q.SPECL [‘acc’, ‘n’] vm_res_entry_tau) >> strip_tac >>
  mp_tac (Q.SPECL [‘n’, ‘acc + 2’] vm_spec_loop_final) >> strip_tac >>
  ‘vm_sim_R
     <| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt (acc + 2))); (t "n", VNum (NInt (&n)))] vm_loop_body;
        kont := []; mem := vm_spec_mem |>
     <| ctl := Eval [(t "n", VNum (NInt (&n))); (t "acc", VNum (NInt (acc + 2)))] vm_loop_spec_body;
        kont := []; mem := vm_res_mem |>’ by
    (simp [vm_sim_R_def] >> disj1_tac >> qexistsl_tac [‘n’, ‘acc + 2’] >> simp []) >>
  mp_tac (Q.SPECL [‘vm_sim_R’,
                   ‘<| ctl := Eval [(t "prog", vm_loop_tail); (t "acc", VNum (NInt (acc + 2))); (t "n", VNum (NInt (&n)))] vm_loop_body;
                       kont := []; mem := vm_spec_mem |>’,
                   ‘<| ctl := Eval [(t "n", VNum (NInt (&n))); (t "acc", VNum (NInt (acc + 2)))] vm_loop_spec_body;
                       kont := []; mem := vm_res_mem |>’,
                   ‘k''’, ‘c_f’,
                   ‘Normal (VNum (NInt (acc + 2 + 3 + 5 * &n)))’]
                  tau_sim_det_equiv) >>
  simp [vm_sim_is_tau_sim] >> strip_tac >>
  ‘acc + 2 + 3 + 5 * &n = acc + 5 + 5 * &n’ by intLib.ARITH_TAC >>
  fs [] >>
  qexistsl_tac [‘k + k''’, ‘k' + n_r’] >>
  simp [go_def] >>
  conj_tac
  >- (
    qpat_x_assum ‘tau_reach k _ _’
      (fn th => REWRITE_TAC [MATCH_MP tau_reach_run th]) >>
    irule tau_reach_final_run >>
    qexistsl_tac [‘c_f’, ‘k''’] >> simp []
  )
  >> (
    qpat_x_assum ‘tau_reach k _ _’
      (fn th => REWRITE_TAC [MATCH_MP tau_reach_run th]) >>
    qpat_x_assum ‘tau_reach k' _ _’
      (fn th => REWRITE_TAC [MATCH_MP tau_reach_run th]) >>
    simp [] >>
    ONCE_REWRITE_TAC [EQ_SYM_EQ] >>
    irule tau_reach_final_run >>
    qexistsl_tac [‘c_f’, ‘k''’] >> simp []
  )
QED

val _ = export_theory();
