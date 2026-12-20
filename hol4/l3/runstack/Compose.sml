val _ = solve "run_stack"
 (rpt gen_tac >> strip_tac >>
  drule_all run_adjust >> strip_tac >>
  `regs 2 && 7w = 0w` by fs [runStackLayout021_def] >>
  `((2 =+ (regs 2 - 176w)) regs) 2 && 7w = 0w` by
     fs [combinTheory.UPDATE_def,SIMP_RULE (srw_ss()) [] run_align] >>
  `!p. ex p ==> 176 <= w2n (p - ((2 =+ (regs 2 - 176w)) regs) 2)` by
     (simp [combinTheory.UPDATE_def] >>
      fs [runStackLayout021_def] >> rpt strip_tac >> first_x_assum irule >> simp [runStackLive021_def,stackLive021_def]) >>
  MAP_EVERY (fn th => drule_all th >> strip_tac) runStores >>
  mp_tac (Q.SPECL [`ex`,`regs 10`,`fp`,`m`,`st.MEM8`,`regs`] run_live) >>
  simp [] >> disch_tac >>
  assume_tac (Q.SPECL [`m`,`regs`] run_saved) >>
  assume_tac (Q.SPECL [`m`,`regs`,`fp`] run_outer) >>
  rewrite_tac (FUNPOW_SUC :: CONJUNCT1 FUNPOW :: map numLib.num_CONV [“8”,“7”,“6”,“5”,“4”,“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,runStackMem021_def,SIMP_RULE (srw_ss()) [] run_align,combinTheory.UPDATE_def] >>
  rpt strip_tac >> fs []);
