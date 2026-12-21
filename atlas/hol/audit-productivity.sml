load "ProgressTheory"; load "ProductiveTheory"; load "AllKeysTheory";
load "EmbeddingTheory"; load "LoopRowsTheory"; load "RowMachineTheory"; load "LoopMachineTheory"; load "EffectRowsTheory";
val _ = let
 fun check t n =
  let val th=GEN_ALL(DB.fetch t n)
  in if null(hyp th) andalso null(free_vars(concl th)) andalso
      (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))
     then print ("SEALED "^t^"."^n^"\n")
     else raise Fail ("unsafe "^t^"."^n) end
 fun group(t,ns) =
   if null(DB.axioms t) then app (check t) ns else raise Fail ("axioms in "^t)
 in
 app group [
  ("Measure",["stable_bind","stable_branch"]),
  ("Progress","split_down"::map (fn s=>s^"_settles") (String.tokens Char.isSpace
   "seen select params collect gather drive variable args known branch primitive unary small binary arithmetic enter holes room pattern decide matches instance whistle embeds clamp_weight weight embed widen generalize fold actuals shapeof material project split accept agree msg couple growing rising")),
  ("Keys",["join_ok","generalization","accepts_value","instance_ok","cap_mono","capped_children","weight_ok","embed_ok","growing_ok","embeds_ok"]),
  ("Search",["whistle_ok","matches_ok","actuals_ok","fold_ok","decide_ok","pattern_ok","enter_ok"]),
  ("KeySound",["enter_all","selected_key","strict_arguments","enter_preservation"]),
  ("Productive",["productive","drive_success","enabled_row","online_success"]),
  ("Embedding",["home_size","filter_exact","atom_exact","embed_exact","literal_shape","overflow_regression"]),
  ("SyntaxRows",["fixed_sound","syntax_sound","derive_rows","syntax_all_keys","syntax_root"]),
  ("SymbolicRows",["realize_zip","known_fixed","template_sound","checked_syntax","checked_keys","checked_entry","checked_heap","reject_unlisted","reject_wrong_target","reject_erased_perform"]),
  ("RowMachine",["values_args","operate_prim","literal_model","spine_length","named_model","expression_model","machine_rows","generated_heap"]),
  ("LoopMachine",["source_index","target_index","recursive_by_syntax"]),
  ("EffectRows",["one_row","send_generated","send_table","send_entry","send_effect","send_index","send_observation","send_source_index","send_by_syntax"]),
  ("LoopRows",["loop_generated","loop_scanned","loop_template","loop_table","actual_loop"]),
  ("AllKeys",["deriv_sound","selected_edge","all_keys","every_key_heap","root_agreement"])];
 print "PRODUCTIVITY AUDIT PASS\n"
 end;
