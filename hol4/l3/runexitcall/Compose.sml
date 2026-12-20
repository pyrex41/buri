val run_exit_call = solve "run_exit_call"
 (rpt gen_tac >> strip_tac >>
  drule_all exit_auipc >> strip_tac >>
  drule_all exit_jalr >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def] >>
  rw [] >> gvs []);
