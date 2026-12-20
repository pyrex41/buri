val dispatch_slot = solve "dispatch_slot"
 (rpt gen_tac >> strip_tac >>
  drule_all checked_run_lookup >> simp [LET_THM] >> strip_tac >>
  drule_all checked_run_transfer >> simp [LET_THM] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “5 + 6”),FUNPOW_ADD] >>
  fs [LET_THM,hostFrameL3021_def,runDestination021_def,runTarget021_def,runTransferSum021_def]);

val dispatch_table = solve "dispatch_table"
 (rpt gen_tac >> strip_tac >>
  drule_all checked_table_lookup >> disch_tac >>
  drule_all dispatch_slot >> simp [LET_THM]);
