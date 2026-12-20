val primitive_stack = solve "primitive_stack"
 (rpt gen_tac >> strip_tac >>
  drule_all push_sp >> strip_tac >>
  drule_all stack_code_keep >> disch_tac >>
  `regs 2 && 7w = 0w` by fs [stackLayout021_def] >>
  mp_tac (Q.SPECL [`m`,`ex`,`(2 =+ (regs 2 - 16w)) regs`,`Next st`] push_link) >>
  fs [combinTheory.UPDATE_def,SIMP_RULE (srw_ss()) [] push_align] >> strip_tac >>
  mp_tac (Q.SPECL [`storeLE021 SOME m ((regs 2 - 16w) + 8w) (regs 1)`,`ex`,
      `(2 =+ (regs 2 - 16w)) regs`,`Next (Next st)`] push_saved) >>
  fs [combinTheory.UPDATE_def,SIMP_RULE (srw_ss()) [] push_align] >> strip_tac >>
  mp_tac (Q.SPECL [`regs 2`,`ex`,`regs 10`,`regs 8`,`m`,`st.MEM8`,`regs 8`,`regs 1`] stack_live) >> simp [] >> disch_tac >>
  assume_tac (Q.SPECL [`m`,`regs 2 - 16w`,`regs 8`,`regs 1`] stack_read) >>
  rewrite_tac [numLib.num_CONV “3”,numLib.num_CONV “2”,numLib.num_CONV “1”,FUNPOW_SUC,CONJUNCT1 FUNPOW] >>
  fs [LET_THM,hostFrameL3021_def,stackMem021_def,SIMP_RULE (srw_ss()) [] push_align,combinTheory.UPDATE_def] >>
  rpt strip_tac >> fs []);
