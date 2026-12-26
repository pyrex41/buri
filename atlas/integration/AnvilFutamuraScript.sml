open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory;
val _ = new_theory "AnvilFutamura";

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

Definition go_env_def:
  go_env fuel rho e w = run P0 respond quiet (λw. w) fuel
    <| ctl := Eval rho e; kont := []; mem := s0 |> w
End

Definition futRun_def:
  futRun fnName fuel bytes v =
    OPTION_MAP (λds. go_env fuel [(t "ARG", v)]
      (installDefs ds (call fnName [var "ARG"])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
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
(* Concrete bundle parsing & dynamic helper extraction                 *)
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

Theorem lookup_V0_single:
  ∀v0. lookup (t "V0") [(t "V0", v0)] = SOME v0
Proof
  gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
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

Theorem lookup_V1_let:
  ∀v1 v0. lookup (t "V1") [(t "V1", v1); (t "V0", v0)] = SOME v1
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V0_triple:
  ∀v0 v1 v2. lookup (t "V0") [(t "V0", v0); (t "V1", v1); (t "V2", v2)] = SOME v0
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V1_triple:
  ∀v0 v1 v2. lookup (t "V1") [(t "V0", v0); (t "V1", v1); (t "V2", v2)] = SOME v1
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem lookup_V2_triple:
  ∀v0 v1 v2. lookup (t "V2") [(t "V0", v0); (t "V1", v1); (t "V2", v2)] = SOME v2
Proof
  rpt gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem sym_eq_add_const: text_eqb (t "add-const") (t "add-const") = T
Proof EVAL_TAC
QED

Theorem sym_eq_add_const_add_var: text_eqb (t "add-const") (t "add-var") = F
Proof EVAL_TAC
QED

Theorem sym_eq_add_var_add_const: text_eqb (t "add-var") (t "add-const") = F
Proof EVAL_TAC
QED

Theorem sym_eq_add_var: text_eqb (t "add-var") (t "add-var") = T
Proof EVAL_TAC
QED

Theorem sym_eq_price_tax: text_eqb (t "price") (t "tax") = F
Proof EVAL_TAC
QED

Theorem sym_eq_tax_price: text_eqb (t "tax") (t "price") = F
Proof EVAL_TAC
QED

Theorem sym_eq_price: text_eqb (t "price") (t "price") = T
Proof EVAL_TAC
QED

Theorem sym_eq_add: text_eqb (t "add") (t "add") = T
Proof EVAL_TAC
QED

Theorem sym_eq_add_repeat: text_eqb (t "add") (t "repeat") = F
Proof EVAL_TAC
QED

Theorem sym_eq_repeat_add: text_eqb (t "repeat") (t "add") = F
Proof EVAL_TAC
QED

Theorem sym_eq_repeat: text_eqb (t "repeat") (t "repeat") = T
Proof EVAL_TAC
QED

val step_ss =
  [next_def, eval_move_def, ret_move_def, throw_move_def,
   push_def, continue_with_def, pout_config_def, prim_move_def,
   call_named_def, prim_rule_def,
   rule_equal_def, rule_consp_def, rule_cons_def, rule_hd_def, rule_tl_def,
   rule_arith_def, int_or_def, num_cmp_def,
   ret_def, dom_def, P0_def,
   call_def, var_def,
   lookup_scale_add_spec, lookup_lookup_spec, lookup_run_prog_spec,
   lookup_fast_pipeline_spec, lookup_exec_loop_spec, lookup_run_loop_spec,
   lookup_fast_pipeline_res, lookup_loop_helper_res, lookup_run_loop_res,
   lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
   lookup_hd_spec, lookup_tl_spec, lookup_add_spec, lookup_sub_spec,
   lookup_eq_res, lookup_add_res, lookup_sub_res,
   lookup_V0_single, lookup_V0_pair, lookup_V1_pair, lookup_V1_let,
   lookup_V0_triple, lookup_V1_triple, lookup_V2_triple,
   sym_eq_add_const, sym_eq_add_const_add_var, sym_eq_add_var_add_const, sym_eq_add_var,
   sym_eq_price_tax, sym_eq_tax_price, sym_eq_price,
   sym_eq_add, sym_eq_add_repeat, sym_eq_repeat_add, sym_eq_repeat,
   s_spec_heap, s_res_heap,
   prim_arity_def, eq_depth_def, kl_eq_def, eq_go_def, opaque_value_def];

Theorem int_of_num_suc_eq_0: ∀n. (&(SUC n) = (0:int)) ⇔ F
Proof intLib.ARITH_TAC
QED

Theorem int_of_num_0_eq_suc: ∀n. ((0:int) = &(SUC n)) ⇔ F
Proof intLib.ARITH_TAC
QED

(* Wait until install_*_tau (which need EVAL on s_spec/s_res) before installing fast step_conv. *)
val step_compset_ready = ref false;
fun init_step_conv () =
  if !step_compset_ready then () else
    let
      val _ = computeLib.del_consts
        [“scale_add_body”, “lookup_body”, “run_prog_body”,
         “fast_pipeline_spec_body”, “exec_loop_body”, “run_loop_spec_body”,
         “fast_pipeline_res_body”, “loop_helper_body”, “run_loop_res_body”,
         “s_spec”, “s_res”];
      val eval_lhs = CONV_RULE (LAND_CONV computeLib.EVAL_CONV);
      val _ = computeLib.add_funs
        ([s_spec_heap, s_res_heap,
          int_of_num_suc_eq_0, int_of_num_0_eq_suc] @
         map eval_lhs
           [lookup_scale_add_spec, lookup_lookup_spec, lookup_run_prog_spec,
            lookup_fast_pipeline_spec, lookup_exec_loop_spec, lookup_run_loop_spec,
            lookup_fast_pipeline_res, lookup_loop_helper_res, lookup_run_loop_res,
            lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
            lookup_hd_spec, lookup_tl_spec, lookup_add_spec, lookup_sub_spec,
            lookup_eq_res, lookup_add_res, lookup_sub_res,
            sym_eq_add_const, sym_eq_add_const_add_var, sym_eq_add_var_add_const, sym_eq_add_var,
            sym_eq_price_tax, sym_eq_tax_price, sym_eq_price,
            sym_eq_add, sym_eq_add_repeat, sym_eq_repeat_add, sym_eq_repeat]);
      val _ = step_compset_ready := true
    in () end;

fun step_once_tac (asl, w) =
  let
    val _ = init_step_conv ()
    val (_, body) = dest_exists w
    val c1 = el 2 (snd (strip_comb body))
    val nxt_th = computeLib.EVAL_CONV “next P0 ^c1”
    val rhs_tm = rhs (concl nxt_th)
    val (hd_tm, _) = strip_comb rhs_tm
    val _ = if same_const hd_tm ``MTau`` then () else failwith "not MTau"
  in
    MATCH_MP_TAC (MATCH_MP tau_reach_step nxt_th) (asl, w)
  end;

val tau_run = rpt step_once_tac;

fun is_t_app tm =
  is_comb tm andalso same_const (rator tm) ``t``;

val eval_t_conv = ONCE_DEPTH_CONV (fn tm => if is_t_app tm then computeLib.EVAL_CONV tm else failwith "not t");

fun trans_with_tac th (asl, w) =
  let
    val _ = init_step_conv ()
    val (_, body) = dest_exists w
    val c1 = el 2 (snd (strip_comb body))
    val (qvs, _) = strip_forall (concl th)
    val th' = SPEC_ALL th
    val (_, th_r) = dest_exists (concl th')
    val th_c1_orig = el 2 (snd (strip_comb th_r))
    val c1_eq = eval_t_conv th_c1_orig handle UNCHANGED => REFL th_c1_orig
    val th_c1 = rhs (concl c1_eq)
    val fixed = HOLset.difference (FVL [th_c1] empty_tmset, HOLset.fromList Term.compare qvs)
    val (tm_s, ty_s) =
      match_terml [] fixed th_c1 c1
      handle HOL_ERR _ => match_terml [] fixed th_c1_orig c1
    val used_eq = if can (match_terml [] fixed th_c1) c1 then c1_eq else REFL th_c1_orig
    val inst_th = INST_TY_TERM (tm_s, ty_s) th'
    val inst_c1_eq = INST_TY_TERM (tm_s, ty_s) used_eq
    val inst_th' = PURE_ONCE_REWRITE_RULE [inst_c1_eq] inst_th
  in
    HO_MATCH_MP_TAC (MATCH_MP tau_reach_trans_ex inst_th') (asl, w)
  end;

(* ------------------------------------------------------------------ *)
(* Installation lemmas                                                 *)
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
  (* step 1: add-const 0 *)
  simp [run_prog_body_def] >> tau_run >>
  trans_with_tac scale_add_0_tau >> tau_run >>
  (* step 2: add-var price *)
  simp [run_prog_body_def] >> tau_run >>
  trans_with_tac lookup_price_tau >> tau_run >>
  (* step 3: add-const 5 *)
  simp [run_prog_body_def] >> tau_run >>
  trans_with_tac scale_add_5_tau >> tau_run >>
  (* step 4: empty prog *)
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
    (* add 2 *)
    simp [exec_loop_body_def] >> tau_run >>
    (* empty prog *)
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
