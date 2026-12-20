val integer_result = solve "integer_result"
 (rpt gen_tac >> strip_tac >>
  drule_all checked_run_untag >> simp [LET_THM] >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`runUntagRegs021 r`,`FUNPOW Next 3 st`]
         checked_op_route_arithmetic) >>
  impl_tac >- fs [runUntagRegs021_def,combinTheory.UPDATE_APPLY] >>
  simp [LET_THM] >> strip_tac >>
  drule_all checked_run_op_calc >> simp [LET_THM] >> strip_tac >>
  drule_all checked_run_range >> simp [LET_THM] >> strip_tac >>
  Cases_on `sub` >>
  fs [LET_THM,runFits021_def,runValue021_def,runUntagRegs021_def,
      hostFrameL3021_def,combinTheory.UPDATE_APPLY] >>
  rewrite_tac [GSYM (EVAL “5 + (2 + (3 + 3))”),GSYM (EVAL “5 + (2 + (4 + 3))”),
               FUNPOW_ADD] >> fs [] >> metis_tac [WORD_ADD_COMM]);
