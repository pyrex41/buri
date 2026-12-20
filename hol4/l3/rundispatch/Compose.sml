val overflow_dispatch = solve "overflow_dispatch"
 (rpt gen_tac >> rewrite_tac [arithmeticDispatch021_def] >> strip_tac >>
  drule_all checked_run_frame >> simp [LET_THM] >> strip_tac >>
  fs [runLiveEntry021_def] >>
  drule_all dispatch_code >> strip_tac >>
  `runOperands021 (bridgeMem021 SOME m regs y)
     (regs 9) (regs 19) (regs 8) (regs 18) y`
     by (match_mp_tac checked_bridge_operands >> qexists_tac `ex` >> fs [bridgeEntry021_def]) >>
  `runOperands021 (runStackMem021 SOME (bridgeMem021 SOME m regs y) r)
     (regs 9) (regs 19) (regs 8) (regs 18) y`
     by (mp_tac (Q.SPECL [`bridgeMem021 SOME m regs y`,
        `runStackMem021 SOME (bridgeMem021 SOME m regs y) r`,
        `regs 9`,`regs 19`,`regs 8`,`regs 18`,`y`,`ex`,`regs 2 - 16w`] after_frame) >> simp []) >>
  `runTransferArgs021 (runStackMem021 SOME (bridgeMem021 SOME m regs y) r)
     (regs 9) (regs 18) y` by
     fs [runTransferArgs021_def,runOperands021_def,bridgeEntry021_def,callEntry021_def,
         overflowEntry021_def,transferLayout021_def] >>
  `r 1 = 0x1da72w /\ r 8 = regs 9 /\ r 9 = regs 9 /\ r 10 = regs 9 /\
   r 11 = (if sub then 1w else 0w) /\ r 18 = entry_pc021 sub + 254w /\ r 19 = regs 19`
     by gvs [bareStateL3021_def,combinTheory.UPDATE_APPLY] >>
  mp_tac (Q.SPECL [`table`,`runStackMem021 SOME (bridgeMem021 SOME m regs y) r`,
    `ex`,`(12 =+ 148w) ((2 =+ (regs 2 - 192w)) r)`,`FUNPOW Next 58 st`,`regs 18`,`y`] dispatch_table) >>
  `runOffset021 table (r 11) = 0xfffc0694w /\
    runDestination021 (runOffset021 table (r 11)) = 0x1dc34w`
    by (mp_tac (Q.SPECL [`table`,`runStackMem021 SOME (bridgeMem021 SOME m regs y) r`,`r 11`]
       checked_arithmetic_slots) >> impl_tac >- (Cases_on `sub` >> fs []) >> strip_tac >> simp []) >>
  `w2n (r 11) < 149` by (Cases_on `sub` >> fs []) >>
  impl_tac >- (Cases_on `sub` >> fs [combinTheory.UPDATE_APPLY]) >>
  strip_tac >>
  rewrite_tac [GSYM (EVAL “11 + 58”),FUNPOW_ADD] >>
  rpt conj_tac >>
  TRY (map_every qexists_tac [`runStackMem021 SOME (bridgeMem021 SOME m regs y) r`,
    `runTransferRegs021 ((12 =+ 148w) ((2 =+ (regs 2 - 192w)) r)) 0xfffc0694w (regs 18) y`]) >>
  fs [LET_THM,runDestination021_def,bareStateL3021_def,runTransferRegs021_def,runTransferSum021_def,
      runSelectorRegs021_def,combinTheory.UPDATE_APPLY]);
