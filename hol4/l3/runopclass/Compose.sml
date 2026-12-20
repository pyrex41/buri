val op_class = solve "op_class"
 (rpt gen_tac >> strip_tac >>
  drule_all op_sext >> strip_tac >>
  drule_all op_li >> strip_tac >>
  drule_all op_branch >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  gvs [hostFrameL3021_def,combinTheory.UPDATE_def,LET_THM]);

val _ = solve "op_arithmetic"
 (Cases >> rpt gen_tac >> strip_tac >>
  drule_all op_class >>
  fs [runOpWord021_def,bareStateL3021_def,LET_THM,combinTheory.UPDATE_def] >>
  strip_tac >> simp []);
