val raise_root = solve "raise_root"
 (rpt gen_tac >> strip_tac >>
  drule_all raise_addi >> strip_tac >>
  drule_all raise_mv >> strip_tac >>
  drule_all raise_auipc >> strip_tac >>
  drule_all raise_jalr >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def] >>
  rw [] >> gvs []);
