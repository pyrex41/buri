val exit_setup_composed = solve "exit_setup_composed"
 (rpt gen_tac >> strip_tac >>
  MAP_EVERY (fn th => drule_all th >> simp [combinTheory.UPDATE_APPLY] >> strip_tac)
    [exit_setup_0,exit_setup_1,exit_setup_2,exit_setup_3,exit_setup_4] >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“5”,“4”,“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def] >>
  rw [] >> gvs []);
