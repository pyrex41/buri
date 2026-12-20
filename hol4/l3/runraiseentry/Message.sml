val raise_message = solve "raise_message"
 (rewrite_tac [raiseEntry021_def,messageImage021_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum (mp_tac o Q.SPEC `p`) >> impl_tac >- asm_rewrite_tac [] >>
  strip_tac >>
  `runLiveEntry021 sub image table m ex regs y ret st`
    by fs [arithmeticDispatch021_def] >>
  `bridgeEntry021 sub image m ex regs y ret st`
    by fs [runLiveEntry021_def] >>
  `overflowExitEntry021 sub image table m ex regs y ret st`
    by fs [overflowExitEntry021_def,raiseSites021_def] >>
  `integerEntry021 sub image table m ex regs y ret st`
    by fs [integerEntry021_def,raiseSites021_def,exitSites021_def] >>
  `st.MEM8 p = EL (w2n (p - 0x5940aw)) overflowText021`
    by (fs [bridgeEntry021_def,callEntry021_def,overflowEntry021_def,bareStateL3021_def] >>
        first_assum irule >> simp []) >>
  drule_all checked_overflow_run >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all checked_run_frame >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  `(FUNPOW Next 49 st).MEM8 p = st.MEM8 p`
    by (qpat_x_assum `!q. helperLive021 _ _ q ==> _` (mp_tac o Q.SPEC `p`) >>
        simp [helperLive021_def]) >>
  `(FUNPOW Next 58 st).MEM8 p = (FUNPOW Next 49 st).MEM8 p`
    by (qpat_x_assum `!q. runStackLive021 _ _ _ _ q ==> _` (mp_tac o Q.SPEC `p`) >>
        simp [runStackLive021_def,stackLive021_def]) >>
  drule_all checked_overflow_dispatch >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all checked_overflow_integer >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all checked_overflow_exit >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `hostFrameL3021 (FUNPOW Next 77 _) _` (fn h =>
    PURE_REWRITE_TAC [CONJUNCT1 (CONJUNCT2 (REWRITE_RULE [hostFrameL3021_def] h))]) >>
  qpat_x_assum `hostFrameL3021 (FUNPOW Next 69 _) _` (fn h =>
    PURE_REWRITE_TAC [CONJUNCT1 (CONJUNCT2 (REWRITE_RULE [hostFrameL3021_def] h))]) >>
  qpat_x_assum `hostFrameL3021 (FUNPOW Next 58 _) _` (fn h =>
    PURE_REWRITE_TAC [CONJUNCT1 (CONJUNCT2 (REWRITE_RULE [hostFrameL3021_def] h))]) >>
  qpat_x_assum `(FUNPOW Next 58 st).MEM8 p = _` (fn h => rewrite_tac [h]) >>
  qpat_x_assum `(FUNPOW Next 49 st).MEM8 p = _` (fn h => rewrite_tac [h]) >>
  asm_rewrite_tac []);
