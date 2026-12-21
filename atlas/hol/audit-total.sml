load "ActiveKeysTheory";
load "ActiveSearchTheory";
load "ReadyTheory";
load "NumbersTheory";
load "FoldTotalTheory";
load "ProjectionTheory";
load "FrontierTheory";
load "PrimitivesTheory";
load "GrammarTheory";
load "DriveTotalTheory";
load "EveryRowTheory";
load "TotalityTheory";
load "RelabelTheory";
load "RelabelFactsTheory";
load "RelabelOpsTheory";
load "EquivarianceTheory";
load "EscapingTheory";
load "CaptureBoundaryTheory";
load "ProtectedTheory";
load "ProtectedIssueTheory";
load "CoreTotalTheory";
val _=let
 fun inspect (name,labels) =
   let val _=if null(DB.axioms name) then () else raise Fail ("axioms in "^name)
       fun check s =
         let val th=GEN_ALL(DB.fetch name s)
         in if null(hyp th) andalso null(free_vars(concl th)) andalso
             (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))
            then print("PASS "^name^"."^s^"\n") else raise Fail ("unsafe "^s) end
   in app check (String.tokens Char.isSpace labels) end
in app inspect [
 ("ActiveKeys","split_ok join_pair dynamic_keys same_key join_ok generalize_cons generalization agree_pair accept_shape accepts_value instance_cons instance_ok cost_pos cap_mono capped_children clamp_ok weight_step weight_ok rising_ok embed_num embed_atom embed_pair atom_embed embed_ok alternatives growing_ok embeds_cons embeds_ok whistle_same"),
 ("ActiveSearch","whistle_ok matches_same matches_ok known_ok actuals_cons actuals_ok fold_ok widen_none widen_some decide_some decide_none self_retains decide_ok pattern_ok enter_step enter_ok"),
 ("Ready","scan_list scan_op tidy_sym tidy_quote tidy_other tidy_view tidy_parts tidy_cons"),
 ("Numbers","safe_times small_run arith_ok"),
 ("FoldTotal","binary_ok unary_ok"),
 ("Projection","material_total ordinary project_total"),
 ("Frontier","active_holes_run active_actuals_run active_frontier blanks_ok bounded_blank compatible_history shapes_total prune_tidy tidy_edge enter_productive"),
 ("Primitives","known_lit known_other unary_call binary_call dynamic_call plain_call view_call folded_tidy split_tidy literal_head head_total primitive_total"),
 ("Grammar","here slot params_total"),
 ("DriveTotal","tidy_lam tidy_eff branch_ok syntax_op_total syntax_total"),
 ("EveryRow","arities select_all root_legal path_encoded row_total"),
 ("Totality","choose_rows finite_frontier all_sources unconditional_productivity"),
 ("Relabel","address_cases graph_bij rd_related rd_equal"),
 ("RelabelFacts","addr_inj env_lookup code_lookup heap_lookup used_re cap_re renv_empty close_re args_re zip_re next_re bad_re"),
 ("RelabelOps","sym_re nil_re globals_re one_re two_re step_re"),
 ("Equivariance","renv_cons eval_re enter_re initial_re"),
 ("Escaping","logR_cons rr_timeout rr_state dialogue_re replay_re escaping_sound"),
 ("CaptureBoundary","nested_wf nested_issued nested_link alias_counterexample"),
 ("Protected","protected_alias protect_cert protected_escape generated_escape"),
 ("ProtectedIssue","apply_lambda protected_issued protected_link protected_run"),
 ("CoreTotal","formals_eq packed_eq lookup_sig inv_form seq_form op_form core_syntax packed_table sig_names admissible_wf core_productive table_size frontier_count pin_argc widen found_in keep_valid pin_valid pin_rows_valid row_names pin_admissible source_productive")];
 print "TOTAL AUDIT PASS\n" end;
