val _ = solve "roots_growth_boundary"
 (rw [roots021_valid_def,roots021_capacity_def] >> decide_tac);
val _ = solve "roots_push_growth_or_fatal"
 (rw [roots021_valid_def,roots021_capacity_def,roots021_push_def] >>
  gvs [] >> decide_tac);
val _ = solve "roots_pop_preserves_prefix"
 (rw [roots021_valid_def,roots021_pop_def,roots021_push_def,roots021_capacity_def] >>
  gvs [] >> TRY decide_tac >>
  TRY (irule MOD_UNIQUE >> qexists_tac `1` >> decide_tac));
