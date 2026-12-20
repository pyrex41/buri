val overflow_raise = solve "overflow_raise"
 (rpt gen_tac >> strip_tac >>
  first_assum (assume_tac o MATCH_MP raise_message) >>
  fs [raiseEntry021_def] >>
  `overflowExitEntry021 sub image table m ex regs y ret st`
    by fs [overflowExitEntry021_def,raiseSites021_def] >>
  drule_all checked_overflow_exit >> simp [LET_THM] >> strip_tac >>
  drule_all raise_code >> strip_tac >>
  drule_all checked_exit_setup_composed >> simp [LET_THM] >> strip_tac >>
  drule_all checked_run_exit_call >> simp [LET_THM] >> strip_tac >>
  `(if sub then 97 else 98) = 2 + (5 + (if sub then 90 else 91))`
     by (Cases_on `sub` >> simp []) >>
  asm_rewrite_tac [FUNPOW_ADD,numLib.num_CONV “2”,numLib.num_CONV “1”,
                   FUNPOW_SUC,CONJUNCT1 FUNPOW] >>
  rpt conj_tac >>
  TRY (map_every qexists_tac [`m'`,
    `(1 =+ 0x1f768w) ((20 =+ 26w) ((13 =+ 1w) ((12 =+ 26w) ((11 =+ 0x5940aw) r))))`]) >>
  fs [bareStateL3021_def,hostFrameL3021_def,combinTheory.UPDATE_APPLY] >>
  metis_tac []);
