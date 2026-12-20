val overflow_exit = solve "overflow_exit"
 (rpt gen_tac >> rewrite_tac [overflowExitEntry021_def] >> strip_tac >>
  `integerEntry021 sub image table m ex regs y ret st`
    by fs [integerEntry021_def,exitSites021_def] >>
  drule_all checked_overflow_integer >> simp [LET_THM] >> strip_tac >>
  drule_all exit_code >> strip_tac >>
  `regs 18 && 3w = 0w /\ y && 3w = 0w /\ ~fit021 (value021 sub (regs 18) y)`
    by fs [arithmeticDispatch021_def,runLiveEntry021_def,bridgeEntry021_def,
           callEntry021_def,overflowEntry021_def] >>
  `r 12 = regs 18 /\ r 21 = y /\ r 14 = (if sub then 1w else 0w)`
    by gvs [bareStateL3021_def] >>
  mp_tac (Q.SPECL [`sub`,`regs 18`,`y`] checked_run_exact) >>
  simp [LET_THM] >> strip_tac >>
  `~runFits021 (runValue021 sub (regs 18) y)` by
    (mp_tac (Q.SPECL [`sub`,`regs 18`,`y`] checked_run_fit) >> simp []) >>
  drule_all integer_result >> simp [LET_THM] >> strip_tac >>
  `(if sub then 90 else 91) = (if sub then 13 else 14) + 77` by (Cases_on `sub` >> simp []) >>
  asm_rewrite_tac [FUNPOW_ADD] >>
  rpt conj_tac >>
  TRY (map_every qexists_tac [`m'`,
    `(11 =+ ((runValue021 sub (regs 18) y + 0x2000000000000000w) >>> 62))
       ((8 =+ runValue021 sub (regs 18) y) ((11 =+ 1w) (runUntagRegs021 r)))`]) >>
  fs [bareStateL3021_def,runFits021_def,runUntagRegs021_def,combinTheory.UPDATE_APPLY] >> metis_tac []);
