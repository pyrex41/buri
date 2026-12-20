val run_range = solve "run_range"
 (rpt gen_tac >> strip_tac >>
  MAP_EVERY (fn th => drule_all th >> simp [combinTheory.UPDATE_APPLY] >> strip_tac)
     [range_one,range_bias,range_sum,range_shift,range_branch] >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“5”,“4”,“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def] >>
  rw [] >> gvs []);
