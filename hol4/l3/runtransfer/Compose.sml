val run_target_even = prove(
 “!v:word64. 1w && (0xfffffffffffffffew && v) = 0w”,blastLib.BBLAST_TAC);

val _ = solve "run_transfer"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`runSelectorRegs021 regs raw`,`st`,`x`] load_first) >>
  fs [runTransferArgs021_def,runSelectorRegs021_def,combinTheory.UPDATE_APPLY] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(12 =+ x) (runSelectorRegs021 regs raw)`,`Next st`,`y`] load_second) >>
  simp [runSelectorRegs021_def,combinTheory.UPDATE_APPLY] >> strip_tac >>
  drule_all add_disp >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  drule_all load_ten >> strip_tac >>
  drule_all jr_disp >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“5”,“4”,“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,runTransferRegs021_def,runSelectorRegs021_def,
      runTransferSum021_def,runTarget021_def,combinTheory.UPDATE_APPLY] >>
  fs [bareStateL3021_def,run_target_even]);
