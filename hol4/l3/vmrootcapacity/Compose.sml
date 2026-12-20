val run_root_capacity = solve "vm_root_capacity"
 (rpt gen_tac >> strip_tac >>
  drule_all root_add >> strip_tac >>
  drule_all root_move >> strip_tac >>
  drule_all root_branch >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def] >>
  rw [] >> gvs []);
