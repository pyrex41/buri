val publish_read = prove(
 “!m a v. readLE021 4 (publish32_021 SOME m a v) a = SOME (v && 0xffffffffw)”,
 rpt gen_tac >>
 `!p. publish32_021 SOME m a v p = if p = a then SOME ((7 >< 0) v) else if p = a + 1w then SOME ((15 >< 8) v) else if p = a + 2w then SOME ((23 >< 16) v) else if p = a + 3w then SOME ((31 >< 24) v) else m p` by simp [publish32_021_def,combinTheory.UPDATE_def,EQ_SYM_EQ] >>
 simp [EVAL “readLE021 4 m a”] >>
 EVAL_TAC >> blastLib.BBLAST_TAC);

val publish_stack = prove(
 “!sp a m v. enterLayout021 sp a ==>
    readLE021 8 (publish32_021 SOME m a v) sp = readLE021 8 m sp /\
    readLE021 8 (publish32_021 SOME m a v) (sp + 8w) = readLE021 8 m (sp + 8w)”,
 rpt gen_tac >> simp [enterLayout021_def] >> strip_tac >>
 simp [EVAL “readLE021 8 m a”,publish_outside]);

val _ = solve "primitive_enter"
 (rpt gen_tac >> strip_tac >>
  drule_all publish_count >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all enter_steps >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  mp_tac (Q.SPECL [`regs 2`,`regs 8 + 968w`,`m`,`regs 10`] publish_stack) >>
  disch_then (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  `FUNPOW Next 4 st = FUNPOW Next 3 (Next st)` by
    (rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >> simp []) >>
  qpat_x_assum `hostFrameL3021 _ _` (strip_assume_tac o REWRITE_RULE [hostFrameL3021_def]) >>
  PURE_ASM_REWRITE_TAC [publish_read] >>
  rpt conj_tac >>
  TRY (gen_tac >> strip_tac >> conj_tac >> match_mp_tac publish_outside >> first_assum ACCEPT_TAC) >>
  gvs [bareStateL3021_def,combinTheory.UPDATE_def,publish_read]);
