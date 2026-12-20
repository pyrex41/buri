open buriL3Bridge021Theory buriL3RunLive021Theory buriL3RunStack021Theory buriL3RunDispatch021Theory buriL3RunIntegerEntry021Theory buriL3RunOverflowExit021Theory buriL3Call021Theory buriL3Overflow021Theory buriL3Stack021Theory;
val raise_protected_bytes = solve "raise_protected_bytes"
 (PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all checked_overflow_raise >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >>
  fs [raiseEntry021_def] >>
  `runLiveEntry021 sub image table m ex regs y ret st`
    by fs [arithmeticDispatch021_def] >>
  `bridgeEntry021 sub image m ex regs y ret st`
    by fs [runLiveEntry021_def] >>
  `overflowExitEntry021 sub image table m ex regs y ret st`
    by fs [overflowExitEntry021_def,raiseSites021_def] >>
  `integerEntry021 sub image table m ex regs y ret st`
    by fs [integerEntry021_def,raiseSites021_def,exitSites021_def] >>
  `?b:word8. m p = SOME b` by fs [protectedKnown021_def] >>
  `st.MEM8 p = b` by (fs [bridgeEntry021_def,callEntry021_def,overflowEntry021_def,bareStateL3021_def] >>
      first_assum irule >> simp []) >>
  drule_all checked_overflow_run >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  drule_all checked_run_frame >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  `(FUNPOW Next 49 st).MEM8 p = st.MEM8 p`
   by (qpat_x_assum `!q. helperLive021 _ _ q ==> _` (mp_tac o Q.SPEC `p`) >>
       simp [helperLive021_def]) >>
  `(FUNPOW Next 58 st).MEM8 p = (FUNPOW Next 49 st).MEM8 p`
   by (qpat_x_assum `!q. runStackLive021 _ _ _ _ q ==> _` (mp_tac o Q.SPEC `p`) >>
       simp [runStackLive021_def,stackLive021_def]) >>
  drule_all checked_overflow_dispatch >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  drule_all checked_overflow_integer >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  drule_all checked_overflow_exit >> PURE_REWRITE_TAC [LET_THM,hostFrameL3021_def] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `_ = runStackMem021 I _ _` kall_tac >>
  qpat_x_assum `_ = bridgeMem021 I _ _ _` kall_tac >>
  asm_rewrite_tac []);
val protected_bare = prove(
 “!m' r pc st m protect.
    bareStateL3021 m' r pc st /\
    (!p:word64. protect p ==> ?b:word8. m p = SOME b /\ st.MEM8 p = b) ==>
    bareStateL3021 (protectedInputMap021 protect m) (λi. GPR (n2w i) st) pc st”,
  PURE_REWRITE_TAC [bareStateL3021_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [n2w_w2n] >> rpt strip_tac >> asm_rewrite_tac []
  >- (fs [protectedInputMap021_def] >> Cases_on `protect a` >> fs [] >> metis_tac [SOME_11])
  >> Cases_on `r' = 0w` >> fs []);
val raise_protected_callee = solve "raise_protected_callee"
 (PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all raise_protected_bytes >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all checked_overflow_raise >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  asm_rewrite_tac [] >> conj_tac
  >- (drule_all protected_bare >> simp []) >>
  fs [countBytesProtected021_def,protectedInputMap021_def]);
