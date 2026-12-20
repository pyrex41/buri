val _ = solve "run_operands"
 (rpt gen_tac >> strip_tac >>
  drule_all checked_overflow_run >> simp [LET_THM] >> strip_tac >>
  `runOperands021 (bridgeMem021 SOME m regs y)
     (regs 9) (regs 19) (regs 8) (regs 18) y`
    by (match_mp_tac bridge_operands >> qexists_tac `ex` >> fs [bridgeEntry021_def]) >>
  simp [] >>
  match_mp_tac operands_stable >> qexists_tac `bridgeMem021 SOME m regs y` >>
  fs [bareStateL3021_def] >> metis_tac []);

val _ = solve "operands_witness"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`image`,`ret`] checked_bridge_witness) >>
  simp [] >> strip_tac >>
  map_every qexists_tac [`m`,`ex`,`regs`,`y`,`st`] >>
  simp [] >> match_mp_tac bridge_operands >>
  qexists_tac `ex` >> fs [bridgeEntry021_def]);
