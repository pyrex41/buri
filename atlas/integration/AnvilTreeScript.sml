open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib;
val _ = new_theory "AnvilTree";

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

(* Installation lemmas run before fast compset deletes s_spec / s_res. *)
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

val {tau_run, trans_with_tac, ...} = mk_eval_step_tac {
  del_consts = [“tree_sum_body”, “mirror_body”, “s_spec”, “s_res”],
  heap_thms = [s_spec_heap, s_res_heap],
  lookup_thms =
    [lookup_tree_sum_spec, lookup_mirror_spec, lookup_fast_sum_spec,
     lookup_tree_sum_res, lookup_fast_sum_res,
     lookup_eq_spec, lookup_consp_spec, lookup_cons_spec,
     lookup_hd_spec, lookup_tl_spec, lookup_add_spec,
     lookup_eq_res, lookup_consp_res, lookup_hd_res, lookup_tl_res, lookup_add_res]
};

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
    simp [kl_tree_def, rev_tree_def, EVAL “t "leaf"”, EVAL “t "node"”] >> irule tau_reach_refl_ex
  )
  >> (
    simp [mirror_body_def] >> tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    first_x_assum trans_with_tac >>
    tau_run >>
    simp [kl_tree_def, rev_tree_def, EVAL “t "leaf"”, EVAL “t "node"”] >> irule tau_reach_refl_ex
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
