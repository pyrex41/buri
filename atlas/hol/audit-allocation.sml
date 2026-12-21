load "ReconstructTheory";
load "WorldLogicTheory";
load "AllocationIRTheory";
load "AllocationKeysTheory";
load "AllocationReplayTheory";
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
 ("Reconstruct","rebuild_pruned exact_consumption restore_exact key_environment transport_pattern rebuild_related every_key selected_rebuild generic_rebuild blanks_rebuild"),
 ("WorldLogic","future_monotone kr_base kr_weaken kr_empty kr_equality kr_install kr_reentry status_complete completion_iff kr_alias kr_shift client_apply client_force paired_hidden hide_left paired_hidden_right hide_right"),
 ("AllocationIR","initial_reservation address_compatible reservation_grows allocate_related shared_stable fresh_distinct shared_separate closed_site captured_site marker_live fresh_lower identity_pair"),
 ("AllocationKeys","split_ok join_pair dynamic_keys same_key join_ok generalize_cons generalization agree_pair accept_shape accepts_value instance_cons instance_ok cost_pos cap_mono capped_children clamp_ok weight_step weight_ok rising_ok embed_num embed_atom embed_pair atom_embed embed_ok alternatives growing_ok embeds_cons embeds_ok whistle_same whistle_ok matches_same matches_ok known_ok actuals_cons actuals_ok fold_ok widen_none widen_some decide_some decide_none self_retains decide_ok pattern_ok enter_step enter_ok params_cons params_ok emit_origin"),
 ("AllocationReplay","online_selected_rebuild online_every_key restored_alias functional_list restore_in_world static_lift dynamic_lift reconstruct_from_residual")];
 print "ALLOCATION AUDIT PASS\n" end;
