open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory;
val _ = new_theory "AnvilTree";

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

Definition treeRun_def:
  treeRun fuel bytes v =
    OPTION_MAP (λds. go_env fuel [(t "ARG", v)]
      (installDefs ds (call "fast-sum" [var "ARG"])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

Datatype:
  btree = BLeaf int | BNode btree btree
End

Definition kl_tree_def:
  (kl_tree (BLeaf z) = VCons (VSym (t "leaf")) (VCons (VNum (NInt z)) VNil)) ∧
  (kl_tree (BNode l r) = VCons (VSym (t "node")) (VCons (kl_tree l) (VCons (kl_tree r) VNil)))
End

Definition rev_tree_def:
  (rev_tree (BLeaf z) = BLeaf z) ∧
  (rev_tree (BNode l r) = BNode (rev_tree r) (rev_tree l))
End

Definition sum_tree_def:
  (sum_tree (BLeaf z) = z) ∧
  (sum_tree (BNode l r) = sum_tree l + sum_tree r)
End

Theorem sum_rev_tree:
  ∀tr. sum_tree (rev_tree tr) = sum_tree tr
Proof
  Induct >> simp [rev_tree_def, sum_tree_def, INT_ADD_COMM]
QED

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
  | NONE => raise Fail "failed to parse spec.kl in AnvilTreeScript";

val res_ds_tm =
  case total (optionSyntax.dest_some o rhs o concl) res_parse_th of
    SOME tm => tm
  | NONE => raise Fail "failed to parse residual.kl in AnvilTreeScript";

Definition tree_sum_body_def:
  tree_sum_body =
    ECond [
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "=" [ESym (t "leaf"); call "hd" [var "V0"]])
                  (EAnd (call "cons?" [call "tl" [var "V0"]])
                        (call "=" [ENil; call "tl" [call "tl" [var "V0"]]]))),
       call "hd" [call "tl" [var "V0"]]);
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "=" [ESym (t "node"); call "hd" [var "V0"]])
                  (EAnd (call "cons?" [call "tl" [var "V0"]])
                        (EAnd (call "cons?" [call "tl" [call "tl" [var "V0"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "tl" [var "V0"]]]])))),
       call "+" [call "tree-sum" [call "hd" [call "tl" [var "V0"]]];
                 call "tree-sum" [call "hd" [call "tl" [call "tl" [var "V0"]]]]]);
      (EBool T, call "shen.f-error" [ESym (t "tree-sum")])
    ]
End

Definition mirror_body_def:
  mirror_body =
    ECond [
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "=" [ESym (t "leaf"); call "hd" [var "V0"]])
                  (EAnd (call "cons?" [call "tl" [var "V0"]])
                        (call "=" [ENil; call "tl" [call "tl" [var "V0"]]]))),
       var "V0");
      (EAnd (call "cons?" [var "V0"])
            (EAnd (call "=" [ESym (t "node"); call "hd" [var "V0"]])
                  (EAnd (call "cons?" [call "tl" [var "V0"]])
                        (EAnd (call "cons?" [call "tl" [call "tl" [var "V0"]]])
                              (call "=" [ENil; call "tl" [call "tl" [call "tl" [var "V0"]]]])))),
       call "cons" [ESym (t "node");
                    call "cons" [call "mirror" [call "hd" [call "tl" [call "tl" [var "V0"]]]];
                                 call "cons" [call "mirror" [call "hd" [call "tl" [var "V0"]]];
                                              ENil]]]);
      (EBool T, call "shen.f-error" [ESym (t "mirror")])
    ]
End

Definition s_spec_def:
  s_spec = install_fun (install_fun (install_fun s0
    (t "tree-sum") [t "V0"] tree_sum_body)
    (t "mirror") [t "V0"] mirror_body)
    (t "fast-sum") [t "V0"] (call "tree-sum" [call "mirror" [var "V0"]])
End

Definition s_res_def:
  s_res = install_fun (install_fun s0
    (t "tree-sum") [t "V0"] tree_sum_body)
    (t "fast-sum") [t "V0"] (call "tree-sum" [var "V0"])
End

Theorem s_spec_heap[simp]: s_spec.heap = []
Proof EVAL_TAC
QED

Theorem s_res_heap[simp]: s_res.heap = []
Proof EVAL_TAC
QED

Theorem lookup_tree_sum_spec: lookup (t "tree-sum") s_spec.gfuns = SOME (FUser [t "V0"] tree_sum_body)
Proof EVAL_TAC
QED

Theorem lookup_mirror_spec: lookup (t "mirror") s_spec.gfuns = SOME (FUser [t "V0"] mirror_body)
Proof EVAL_TAC
QED

Theorem lookup_fast_sum_spec: lookup (t "fast-sum") s_spec.gfuns = SOME (FUser [t "V0"] (call "tree-sum" [call "mirror" [var "V0"]]))
Proof EVAL_TAC
QED

Theorem lookup_tree_sum_res: lookup (t "tree-sum") s_res.gfuns = SOME (FUser [t "V0"] tree_sum_body)
Proof EVAL_TAC
QED

Theorem lookup_fast_sum_res: lookup (t "fast-sum") s_res.gfuns = SOME (FUser [t "V0"] (call "tree-sum" [var "V0"]))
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

Theorem lookup_eq_res: lookup (t "=") s_res.gfuns = SOME (FPrim PEqual)
Proof EVAL_TAC
QED

Theorem lookup_consp_res: lookup (t "cons?") s_res.gfuns = SOME (FPrim PConsP)
Proof EVAL_TAC
QED

Theorem lookup_hd_res: lookup (t "hd") s_res.gfuns = SOME (FPrim PHd)
Proof EVAL_TAC
QED

Theorem lookup_tl_res: lookup (t "tl") s_res.gfuns = SOME (FPrim PTl)
Proof EVAL_TAC
QED

Theorem lookup_add_res: lookup (t "+") s_res.gfuns = SOME (FPrim PAdd)
Proof EVAL_TAC
QED

Theorem lookup_V0_single:
  ∀v0. lookup (t "V0") [(t "V0", v0)] = SOME v0
Proof
  gen_tac >> simp [lookup_def, t_def, of_string_def, text_eqb_def]
QED

Theorem text_eqb_leaf_leaf:
  text_eqb (t "leaf") (t "leaf") = T
Proof EVAL_TAC
QED

Theorem text_eqb_leaf_node:
  text_eqb (t "leaf") (t "node") = F
Proof EVAL_TAC
QED

Theorem text_eqb_node_node:
  text_eqb (t "node") (t "node") = T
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
   lookup_tree_sum_spec, lookup_mirror_spec, lookup_fast_sum_spec,
   lookup_tree_sum_res, lookup_fast_sum_res,
   lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
   lookup_hd_spec, lookup_tl_spec, lookup_add_spec,
   lookup_eq_res, lookup_consp_res, lookup_hd_res, lookup_tl_res, lookup_add_res,
   lookup_V0_single,
   text_eqb_leaf_leaf, text_eqb_leaf_node, text_eqb_node_node,
   s_spec_heap, s_res_heap,
   prim_arity_def, eq_depth_def, kl_eq_def, eq_go_def, opaque_value_def,
   kl_tree_def, rev_tree_def, sum_tree_def];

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
(* Universal tau_reach lemmas for mirror and tree-sum                  *)
(* ------------------------------------------------------------------ *)

Theorem mirror_tau:
  ∀tr K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_tree tr)] mirror_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (kl_tree (rev_tree tr)); kont := K; mem := s_spec|>
Proof
  Induct_on ‘tr’ >> rpt gen_tac
  >- (
    simp [mirror_body_def] >> tau_run >>
    simp [kl_tree_def, rev_tree_def] >> irule tau_reach_refl_ex
  )
  >> (
    simp [mirror_body_def] >> tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    simp [kl_tree_def, rev_tree_def] >> irule tau_reach_refl_ex
  )
QED

Theorem tree_sum_tau_spec:
  ∀tr K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_tree tr)] tree_sum_body;
      kont := K; mem := s_spec|>
    <|ctl := Ret (VNum (NInt (sum_tree tr))); kont := K; mem := s_spec|>
Proof
  Induct_on ‘tr’ >> rpt gen_tac
  >- (
    simp [tree_sum_body_def] >> tau_run >>
    simp [sum_tree_def] >> irule tau_reach_refl_ex
  )
  >> (
    simp [tree_sum_body_def] >> tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    simp [sum_tree_def] >> irule tau_reach_refl_ex
  )
QED

Theorem tree_sum_tau_res:
  ∀tr K. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_tree tr)] tree_sum_body;
      kont := K; mem := s_res|>
    <|ctl := Ret (VNum (NInt (sum_tree tr))); kont := K; mem := s_res|>
Proof
  Induct_on ‘tr’ >> rpt gen_tac
  >- (
    simp [tree_sum_body_def] >> tau_run >>
    simp [sum_tree_def] >> irule tau_reach_refl_ex
  )
  >> (
    simp [tree_sum_body_def] >> tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    simp [sum_tree_def] >> irule tau_reach_refl_ex
  )
QED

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

Theorem install_spec_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (installDefs ^spec_ds_tm (call "fast-sum" [var "ARG"]));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] (call "tree-sum" [call "mirror" [var "V0"]]);
      kont := []; mem := s_spec|>
Proof
  gen_tac >>
  simp [installDefs_def, call_def, var_def] >>
  repeat_n 12 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem install_res_tau:
  ∀v. ∃k. tau_reach k
    <|ctl := Eval [(t "ARG", v)]
        (installDefs ^res_ds_tm (call "fast-sum" [var "ARG"]));
      kont := []; mem := s0|>
    <|ctl := Eval [(t "V0", v)] (call "tree-sum" [var "V0"]);
      kont := []; mem := s_res|>
Proof
  gen_tac >>
  simp [installDefs_def, call_def, var_def] >>
  repeat_n 9 eval_step_once_tac >>
  irule tau_reach_eq_refl >> EVAL_TAC
QED

Theorem fast_sum_spec_tau:
  ∀tr. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_tree tr)] (call "tree-sum" [call "mirror" [var "V0"]]);
      kont := []; mem := s_spec|>
    <|ctl := Ret (VNum (NInt (sum_tree tr))); kont := []; mem := s_spec|>
Proof
  gen_tac >> tau_run >>
  trans_with_tac mirror_tau >>
  tau_run >>
  trans_with_tac tree_sum_tau_spec >>
  simp [sum_rev_tree] >> irule tau_reach_refl_ex
QED

Theorem fast_sum_res_tau:
  ∀tr. ∃k. tau_reach k
    <|ctl := Eval [(t "V0", kl_tree tr)] (call "tree-sum" [var "V0"]);
      kont := []; mem := s_res|>
    <|ctl := Ret (VNum (NInt (sum_tree tr))); kont := []; mem := s_res|>
Proof
  gen_tac >> tau_run >>
  trans_with_tac tree_sum_tau_res >>
  irule tau_reach_refl_ex
QED

(* ------------------------------------------------------------------ *)
(* Main universal theorem                                              *)
(* ------------------------------------------------------------------ *)

Theorem anvil_tree_fast_sum:
  ∀tr. ∃k_s k_r.
    treeRun k_s ^spec (kl_tree tr) = SOME (VDone [] (Normal (VNum (NInt (sum_tree tr))))) ∧
    treeRun k_r ^res (kl_tree tr) = treeRun k_s ^spec (kl_tree tr)
Proof
  gen_tac >>
  simp [treeRun_def, spec_parse_th, res_parse_th, go_env_def] >>
  ‘∃k_s. tau_reach k_s
     <|ctl := Eval [(t "ARG", kl_tree tr)]
         (installDefs ^spec_ds_tm (call "fast-sum" [var "ARG"]));
       kont := []; mem := s0|>
     <|ctl := Ret (VNum (NInt (sum_tree tr))); kont := []; mem := s_spec|>’ by
    (trans_with_tac install_spec_tau >> irule fast_sum_spec_tau) >>
  ‘∃k_r. tau_reach k_r
     <|ctl := Eval [(t "ARG", kl_tree tr)]
         (installDefs ^res_ds_tm (call "fast-sum" [var "ARG"]));
       kont := []; mem := s0|>
     <|ctl := Ret (VNum (NInt (sum_tree tr))); kont := []; mem := s_res|>’ by
    (trans_with_tac install_res_tau >> irule fast_sum_res_tau) >>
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
        “∃d_s d_r.
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "fast-sum") = SOME d_s ∧
           OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "fast-sum") = SOME d_r ∧
           parseTargetHops "fast-sum" ^certBytes = SOME [(d_s, d_r)]”,
        EVAL_TAC >> simp [])
      val _ = save_thm ("anvil_tree_hops_ok", hopsOkTh)
    in () end
  else ();

val _ = export_theory();
