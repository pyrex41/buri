val preserve_table_byte = prove(
 “!ex regs put m y p.
    helperLayout021 ex (regs 8) (regs 9) (regs 2) /\ ex p ==>
    bridgeMem021 put m regs y p = m p”,
 rpt gen_tac >> strip_tac >>
 `helperLive021 ex (regs 8) p /\ stackLive021 ex (regs 9) (regs 8) p`
   by simp [helperLive021_def,stackLive021_def] >>
 `stackLayout021 ex (regs 9) (regs 8) (regs 2) /\
  4 <= w2n (p - (regs 9 + 968w))` by metis_tac [helperLayout021_def] >>
 drule_all (Q.SPECL [`ex`,`regs`,`put`,`m`,`y`,`p`] call_mem_keep) >> strip_tac >>
 mp_tac (Q.SPECL [`regs 2`,`ex`,`regs 9`,`regs 8`,`p`,`put`] stack_keep) >>
 simp [bridgeMem021_def,stackMem021_def,publish_outside] >> strip_tac >> simp []);

val table_live = solve "table_live"
 (rpt gen_tac >> rewrite_tac [runLiveEntry021_def] >> strip_tac >>
  drule_all checked_overflow_run >> simp [LET_THM] >> strip_tac >>
  drule_all prefix_code >> strip_tac >>
  `!p. w2n (p - 0x5d5a0w) < 596 ==>
     bridgeMem021 SOME m regs y p = m p /\
     bridgeMem021 I st.MEM8 regs y p = st.MEM8 p`
     by (rpt strip_tac >> irule preserve_table_byte >>
         qexists_tac `λa. ex a \/ w2n (a - 0x5d5a0w) < 596` >> simp []) >>
  fs [runTable021_def] >> metis_tac []);
