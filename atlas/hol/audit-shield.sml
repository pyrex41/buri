load "NoFoldTheory";
load "ShieldTheory";
load "AnchorsTheory";
load "EmitShieldTheory";
load "ShieldDriveTheory";
load "LiftedTheory";
load "GuardBoundaryTheory";
load "PinnedTheory";
load "KeyReplayTheory";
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
 ("NoFold","keep_arith keep_binary keep_primitive"),
 ("Shield","subset_use cap_agree cap_same extend edit_flex"),
 ("Anchors","scope_higher uses_anchor no_new guarded_lam by_construction shield_higher"),
 ("EmitShield","literal_flex literal_closed emit_used emit_cap emit_flex"),
 ("ShieldDrive","regular_pack scan_pack link_pack push_slot dyn_var binary_rule compiled"),
 ("Lifted","two_rows site_enter site_rows helper_complete root_certificate link_site site_run"),
 ("GuardBoundary","old_front old_drive old_issued old_link old_alias protected_family protected_shape nested_test lifted_certificate"),
 ("Pinned","literal_partial static_slot pinned_drive pinned_timed pinned_output pinned_issued pinned_link pinned_replay pinned_clients pinned_certificate"),
 ("KeyReplay","sub_names dynamic_slots prune_parameters pruned_slot prefix_plan key_plan key_flex key_certificate row_unique row_dynamic_certificate graph_rows")];
 print "SHIELD AUDIT PASS\n" end;
