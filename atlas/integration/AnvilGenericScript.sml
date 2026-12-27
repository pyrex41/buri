open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib
     AnvilRewriteLib AnvilInductLib AnvilSimTheory AnvilSimLib;
val _ = new_theory "AnvilGeneric";

(* Generic runner for pure-integer KLambda targets across arbitrary arities. *)
Definition runGen_def:
  runGen fuel bytes fnName args =
    OPTION_MAP (λds. go fuel (installDefs ds (call fnName (MAP example_int args))) w0)
      (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

Definition hopsEndpoints_def:
  (hopsEndpoints s e [] ⇔ (s = e)) ∧
  (hopsEndpoints s e ((a, b)::hs) ⇔ (s = a) ∧ hopsEndpoints b e hs)
End

Theorem tau_reach_step_num:
  ∀k c1 c2 c3.
    next P0 c1 = MTau c2 ⇒ tau_reach k c2 c3 ⇒ tau_reach (k + 1) c1 c3
Proof
  rpt strip_tac >>
  REWRITE_TAC [GSYM ADD1] >>
  irule (cj 2 tau_reach_rules) >> metis_tac []
QED

Theorem tau_reach_final_run:
  ∀k c1 c2 v fuel w.
    tau_reach k c1 c2 ⇒ next P0 c2 = MFinal v ⇒ k < fuel ⇒
    run P0 respond quiet (λw. w) fuel c1 w = VDone [] v
Proof
  rpt strip_tac >>
  ‘∃n. fuel = k + SUC n’ by (qexists_tac ‘fuel - k - 1’ >> decide_tac) >>
  PURE_ONCE_ASM_REWRITE_TAC [] >>
  dxrule_then (fn th => REWRITE_TAC [th]) tau_reach_run >>
  ONCE_REWRITE_TAC [run_def] >>
  simp [cnext_def, quiet_def, trace_of_def, add_trace_nil]
QED

val genFuel = 2000;
val genFuelTm = numSyntax.term_of_int genFuel;

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

val spec_parse_th = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN”;
val res_parse_th = EVAL “OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN”;

val spec_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) spec_parse_th of
    SOME tm => tm
  | NONE => raise Fail "AnvilGeneric: failed to parse spec.kl";

val res_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) res_parse_th of
    SOME tm => tm
  | NONE => raise Fail "AnvilGeneric: failed to parse residual.kl";

fun defArity dsTm nm =
  let
    val nmTm = stringSyntax.fromMLstring nm
    val th = EVAL “findDef ^nmTm ^dsTm”
  in
    case total (optionSyntax.dest_some o rhs o concl) th of
      NONE => raise Fail ("AnvilGeneric: defun not found for target " ^ nm)
    | SOME defTm =>
        let
          val (psTm, _) = pairSyntax.dest_pair (snd (pairSyntax.dest_pair defTm))
        in
          length (fst (listSyntax.dest_list psTm))
        end
  end;

val _ = AnvilRewriteLib.init_default_rules ();

val cert_path =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then "cert.kl"
  else "certificate.json";

val targets = readTargetNames cert_path;

(* Parse optional cert.kl advice sections for unified dispatch reporting. *)
val cert_text =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let val ins = TextIO.openIn "cert.kl"
        val s = TextIO.inputAll ins
        val _ = TextIO.closeIn ins
    in SOME s end
  else NONE;

val cert_rw_pairs =
  case cert_text of
    SOME s => (AnvilRewriteLib.parse_egraph_rewrites_bytes s handle _ => [])
  | NONE => [];

val cert_datatypes =
  case cert_text of
    SOME s => (AnvilInductLib.parse_datatypes_from_cert_bytes s handle _ => [])
  | NONE => [];

val _ = print ("AnvilGeneric: cert=" ^ cert_path ^
               " targets=" ^ Int.toString (length targets) ^
               " rewrites=" ^ Int.toString (length cert_rw_pairs) ^
               " datatypes=" ^ Int.toString (length cert_datatypes) ^ "\n");

val target_specs =
  map (fn nm =>
    let
      val sa = defArity spec_ds_tm nm
      val ra = defArity res_ds_tm nm
      val _ = if sa = ra then ()
              else raise Fail ("AnvilGeneric: arity mismatch for " ^ nm)
      val _ = if sa >= 0 andalso sa <= 6 then ()
              else raise Fail ("AnvilGeneric: unsupported arity " ^ Int.toString sa ^ " for " ^ nm)
    in (nm, sa) end) targets;

(* ------------------------------------------------------------------ *)
(* Generic fast tau_reach stepper with opaque installed-state lookup   *)
(* ------------------------------------------------------------------ *)

fun collect_calls tm acc =
  if is_comb tm then
    let val (h, args) = strip_comb tm in
      if same_const h ``ECall`` andalso length args = 2 then
        let
          val fn_tm = hd args
          val arg_list = fst (listSyntax.dest_list (el 2 args))
          val acc' = if List.exists (aconv fn_tm) acc then acc else fn_tm :: acc
        in
          List.foldl (fn (a, ac) => collect_calls a ac) acc' arg_list
        end
      else List.foldl (fn (a, ac) => collect_calls a ac) acc args
    end
  else acc;

fun fold_tau [] th = th
  | fold_tau (nxt :: rest) th =
      let
        val th1 = MATCH_MP (MATCH_MP tau_reach_step_num nxt) th
        val th2 = CONV_RULE (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))) th1
      in
        fold_tau rest th2
      end;

fun step_prefix step_conv c maxN stop_pred =
  let
    fun go c acc n =
      if stop_pred c then (n, c, acc)
      else if n >= maxN then raise Fail "AnvilGeneric: install prefix exceeded step limit"
      else
        let
          val nxt = step_conv “next P0 ^c”
          val r = rhs (concl nxt)
          val (h, args) = strip_comb r
        in
          if same_const h ``MTau`` then
            go (hd args) (nxt :: acc) (n + 1)
          else raise Fail ("AnvilGeneric: unexpected non-MTau step in install prefix: " ^ term_to_string r)
        end
    val (n, c_end, rev_steps) = go c [] 0
    val th0 = ISPEC c_end (cj 1 tau_reach_rules)
  in
    (n, c_end, fold_tau rev_steps th0)
  end;

fun step_to_final step_conv c maxN =
  let
    fun go c acc n =
      if n >= maxN then NONE
      else
        let
          val nxt = step_conv “next P0 ^c”
          val r = rhs (concl nxt)
          val (h, args) = strip_comb r
        in
          if same_const h ``MTau`` then
            go (hd args) (nxt :: acc) (n + 1)
          else if same_const h ``MFinal`` then
            let
              val th0 = ISPEC c (cj 1 tau_reach_rules)
              val tau_th = fold_tau acc th0
            in
              SOME (n, c, nxt, hd args, tau_th)
            end
          else NONE
        end
  in
    go c [] 0
  end;

fun is_install_done body_var c =
  let
    val (_, flds) = TypeBase.dest_record c
    val kont_tm = Option.valOf (List.find (fn (k, _) => k = "kont") flds |> Option.map snd)
    val ctl_tm = Option.valOf (List.find (fn (k, _) => k = "ctl") flds |> Option.map snd)
  in
    listSyntax.is_nil kont_tm andalso
    let val (h, args) = strip_comb ctl_tm in
      same_const h ``Eval`` andalso length args = 2 andalso aconv (el 2 args) body_var
    end
  end;

fun prepare_program prefix_name ds_tm =
  let
    val body_var = mk_var ("body", “:expr”)
    val c_init = “<| ctl := Eval [] (installDefs ^ds_tm ^body_var); kont := []; mem := s0 |>”
    val (k_inst, c_end, inst_th_raw) = step_prefix computeLib.EVAL_CONV c_init 500 (is_install_done body_var)
    val _ = if k_inst > 0 then ()
            else raise Fail ("AnvilGeneric: install prefix did not step for " ^ prefix_name)
    val _ = print ("AnvilGeneric: " ^ prefix_name ^ " installed in " ^ Int.toString k_inst ^ " steps\n")
    val (_, flds) = TypeBase.dest_record c_end
    val mem_val = Option.valOf (List.find (fn (k, _) => k = "mem") flds |> Option.map snd)
    val mem_name = prefix_name ^ "_mem"
    val mem_def = new_definition (mem_name ^ "_def", mk_eq (mk_var (mem_name, type_of mem_val), mem_val))
    val mem_const = lhs (concl mem_def)
    val inst_th = GEN body_var (PURE_ONCE_REWRITE_RULE [GSYM mem_def] inst_th_raw)
    val c_end_folded = rhs (concl (PURE_ONCE_REWRITE_CONV [GSYM mem_def] c_end))
    val (_, flds_f) = TypeBase.dest_record c_end_folded
    val ctl_f = Option.valOf (List.find (fn (k, _) => k = "ctl") flds_f |> Option.map snd)
    val rho_val = hd (snd (strip_comb ctl_f))
    val mem_eval_conv = PURE_ONCE_REWRITE_CONV [mem_def] THENC computeLib.EVAL_CONV
    val heap_th = mem_eval_conv “(^mem_const).heap”
    val call_nms_0 = List.foldl (fn (d, ac) => collect_calls d ac) [] (fst (listSyntax.dest_list ds_tm))
    val target_nms = map (fn nm => rhs (concl (EVAL “t ^(stringSyntax.fromMLstring nm)”))) targets
    val call_nms =
      List.foldl (fn (nm, ac) => if List.exists (aconv nm) ac then ac else nm :: ac) call_nms_0 target_nms
    val lookup_ths = map (fn nm => mem_eval_conv “lookup ^nm (^mem_const).gfuns”) call_nms
  in
    { k_inst = k_inst
    , mem_const = mem_const
    , rho_val = rho_val
    , inst_th = inst_th
    , heap_th = heap_th
    , lookup_ths = lookup_ths }
  end;

val spec_info = prepare_program "spec" spec_ds_tm;
val res_info = prepare_program "res" res_ds_tm;

(* Register heap/lookup rewrite rules for opaque installed-memory constants. *)
val eval_lhs = CONV_RULE (LAND_CONV computeLib.EVAL_CONV);
val _ = computeLib.add_funs
  ([int_of_num_suc_eq_0, int_of_num_0_eq_suc,
    #heap_th spec_info, #heap_th res_info] @
   map eval_lhs (#lookup_ths spec_info @ #lookup_ths res_info));

fun eval_target_run {k_inst, mem_const, rho_val, inst_th, heap_th = _, lookup_ths = _} bytes_tm parse_th nm vars =
  let
    val nmTm = stringSyntax.fromMLstring nm
    val argsTm = listSyntax.mk_list (vars, intSyntax.int_ty)
    val argExprsTm = listSyntax.mk_list (map (fn v => “example_int ^v”) vars, “:expr”)
    val bodyTm = “call ^nmTm ^argExprsTm”
    val c_start = “<| ctl := Eval ^rho_val ^bodyTm; kont := []; mem := ^mem_const |>”
    val budget = genFuel - k_inst - 1
  in
    case step_to_final computeLib.EVAL_CONV c_start budget of
      NONE => NONE
    | SOME (k_exec, _, nxt_final, v_tm, exec_th) =>
        let
          val inst_spec = SPEC bodyTm inst_th
          val total_tau =
            CONV_RULE (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV)))
              (MATCH_MP (MATCH_MP tau_reach_trans inst_spec) exec_th)
          val k_total = k_inst + k_exec
          val lt_th = EQT_ELIM (numLib.REDUCE_CONV “^(numSyntax.term_of_int k_total) < ^genFuelTm”)
          val run_eq =
            MATCH_MP
              (MATCH_MP (MATCH_MP tau_reach_final_run total_tau) nxt_final)
              lt_th
          val run_w0 = SPEC “w0” run_eq
          val full_eq =
            CONV_RULE (RAND_CONV (REWRITE_CONV [listTheory.MAP, run_w0]))
              (BETA_RULE (REWRITE_CONV [runGen_def, parse_th, optionTheory.OPTION_MAP_DEF, go_def]
                 “runGen ^genFuelTm ^bytes_tm ^nmTm ^argsTm”))
          val _ = print ("AnvilGeneric: fast tau_reach " ^ nm ^
                         " (inst=" ^ Int.toString k_inst ^
                         " exec=" ^ Int.toString k_exec ^
                         " total=" ^ Int.toString k_total ^ ")\n")
        in
          SOME (full_eq, v_tm)
        end
  end;

fun mkTargetGoal specTm resTm nm arity =
  let
    val nmTm = stringSyntax.fromMLstring nm
    val vars = List.tabulate (arity, fn i => mk_var ("x" ^ Int.toString i, intSyntax.int_ty))
    val argsTm = listSyntax.mk_list (vars, intSyntax.int_ty)
    val v = mk_var ("v", intSyntax.int_ty)
    val eq_tm = “runGen ^genFuelTm ^resTm ^nmTm ^argsTm = runGen ^genFuelTm ^specTm ^nmTm ^argsTm”
    val val_tm = mk_exists (v, “runGen ^genFuelTm ^specTm ^nmTm ^argsTm = SOME (VDone [] (Normal (VNum (NInt ^v))))”)
  in
    list_mk_forall (vars, mk_conj (eq_tm, val_tm))
  end;

val int_poly_tac =
  simp [] >>
  (integerRingLib.INT_RING_TAC
   ORELSE intLib.ARITH_TAC
   ORELSE (rpt (IF_CASES_TAC >> simp []) >>
           (integerRingLib.INT_RING_TAC ORELSE intLib.ARITH_TAC ORELSE simp [] ORELSE gvs [])));

val exists_eq_int = prove(
  “∀x:int. ∃v. x = v”,
  gen_tac >> qexists_tac ‘x’ >> REFL_TAC);

val val_tac =
  simp [] >>
  rpt (IF_CASES_TAC >> simp []) >>
  TRY (CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  irule exists_eq_int;

fun proveOneTarget (nm, arity) =
  let
    val vars = List.tabulate (arity, fn i => mk_var ("x" ^ Int.toString i, intSyntax.int_ty))
    val goal = mkTargetGoal spec res nm arity
    val fast_opt =
      case (eval_target_run spec_info spec spec_parse_th nm vars,
            eval_target_run res_info res res_parse_th nm vars) of
        (SOME (spec_eq, _), SOME (res_eq, _)) => SOME (spec_eq, res_eq)
      | _ => NONE
  in
    case fast_opt of
      SOME (spec_eq, res_eq) =>
        prove(
          goal,
          rpt gen_tac >>
          conj_tac
          >- (REWRITE_TAC [res_eq, spec_eq] >> int_poly_tac)
          >> (REWRITE_TAC [spec_eq] >> val_tac))
    | NONE =>
        prove(
          goal,
          rpt gen_tac >>
          conj_tac
          >- (REWRITE_TAC [runGen_def, res_parse_th, spec_parse_th] >>
              EVAL_TAC >> int_poly_tac)
          >> (REWRITE_TAC [runGen_def, spec_parse_th] >>
              EVAL_TAC >> val_tac))
  end;

fun proveTargets [] _ acc = List.rev acc
  | proveTargets (ts :: rest) idx acc =
      let
        val th = proveOneTarget ts
        val thmName = "anvil_generic_" ^ Int.toString idx
        val _ = save_thm (thmName, th)
      in
        proveTargets rest (idx + 1) (th :: acc)
      end;

val proved_thms = proveTargets target_specs 0 [];
val _ = save_thm ("anvil_generic_all", LIST_CONJ proved_thms);

fun mkHopConj specTm resTm certBytes nm =
  let
    val nmTm = stringSyntax.fromMLstring nm
  in
    “∃d_s d_r hs.
       OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^specTm)) parseDefsN) (findDef ^nmTm) = SOME d_s ∧
       OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^resTm)) parseDefsN) (findDef ^nmTm) = SOME d_r ∧
       parseTargetHops ^nmTm ^certBytes = SOME hs ∧
       hopsEndpoints d_s d_r hs”
  end;

val _ =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let
      val certBytes = bytes "cert.kl"
      val hopGoal = list_mk_conj (map (mkHopConj spec res certBytes) targets)
      val hopTh = prove(
        hopGoal,
        rpt conj_tac >>
        REWRITE_TAC [spec_parse_th, res_parse_th] >>
        EVAL_TAC >> simp [hopsEndpoints_def])
      val _ = save_thm ("anvil_generic_hops_ok", hopTh)
    in () end
  else ();

val _ = export_theory();
