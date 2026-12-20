val run_untag = solve "run_untag"
 (rpt gen_tac >> strip_tac >>
  drule_all untag_first >> strip_tac >>
  drule_all untag_literal >> strip_tac >>
  drule_all untag_second >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,runUntagRegs021_def,combinTheory.UPDATE_APPLY]);
