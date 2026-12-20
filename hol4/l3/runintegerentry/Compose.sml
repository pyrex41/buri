val overflow_integer = solve "overflow_integer"
 (rpt gen_tac >> rewrite_tac [integerEntry021_def] >> strip_tac >>
  drule_all checked_overflow_dispatch >> simp [LET_THM] >> strip_tac >>
  drule_all integer_code >> strip_tac >>
  `regs 18 && 3w = 0w /\ y && 3w = 0w` by
    fs [arithmeticDispatch021_def,runLiveEntry021_def,bridgeEntry021_def,
        callEntry021_def,overflowEntry021_def] >>
  `r 12 = regs 18 /\ r 21 = y /\ r 11 = (if sub then 1w else 0w)`
    by gvs [bareStateL3021_def] >>
  `3w && regs 18 = 0w /\ 3w && y = 0w` by metis_tac [WORD_AND_COMM] >>
  drule_all checked_run_tags >> simp [LET_THM] >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m'`,`ex`,`(14 =+ 0w) ((13 =+ 0w) r)`,
    `FUNPOW Next 4 (FUNPOW Next 69 st)`] checked_op_arithmetic) >>
  impl_tac >- simp [combinTheory.UPDATE_APPLY] >>
  simp [LET_THM,combinTheory.UPDATE_APPLY] >> strip_tac >>
  drule_all checked_run_integer_branch >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “1 + (3 + (4 + 69))”),FUNPOW_ADD,numLib.num_CONV “1”,FUNPOW_SUC,CONJUNCT1 FUNPOW] >>
  rpt conj_tac >>
  TRY (map_every qexists_tac [`m'`,`(15 =+ 3w) ((14 =+ (if sub then 1w else 0w)) ((14 =+ 0w) ((13 =+ 0w) r)))`]) >>
  fs [bareStateL3021_def,hostFrameL3021_def,combinTheory.UPDATE_APPLY] >> metis_tac []);
