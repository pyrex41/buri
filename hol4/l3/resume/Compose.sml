val resume_stub = solve "resume_stub"
 (rpt gen_tac >> strip_tac >>
  drule_all reload_hp >> strip_tac >>
  drule_all cleared_tag >> strip_tac >>
  drule_all branch_cleared >> strip_tac >>
  Cases_on `regs 10 = 26w` >>
  gvs [combinTheory.UPDATE_def,LET_THM,resumeRegs021_def] >>
  TRY (drule_all jr_link >> strip_tac) >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  gvs [hostFrameL3021_def,combinTheory.UPDATE_def]);
