val caller_return = solve "caller_return"
 (rpt gen_tac >> strip_tac >>
  `regs 8 && 7w = 0w` by fs [exitLayout021_def] >>
  drule_all save_result >> simp [LET_THM] >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`storeLE021 SOME m (regs 8 + 32w) (regs 10)`,
                  `ex`,`regs`,`ret`,`Next st`] exit_steps) >>
  simp [LET_THM] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “5 + 1”),FUNPOW_ADD,numLib.num_CONV “1”,FUNPOW_SUC] >>
  gvs [bareStateL3021_def,hostFrameL3021_def,exitRegs021_def,combinTheory.UPDATE_def]);
