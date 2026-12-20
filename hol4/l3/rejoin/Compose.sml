val clear_outside = prove(
 “!a p m. 4 <= w2n (p - a) ==> clear32_021 SOME m a p = m p”,
 rw [clear32_021_def,combinTheory.UPDATE_def] >> gvs []);

val even_link = prove(
 “!sub. 0xFFFFFFFFFFFFFFFEw && (entry_pc021 sub + 254w) = entry_pc021 sub + 254w”,
 Cases >> EVAL_TAC);

val _ = solve "return_dispatch"
 (rpt gen_tac >> rewrite_tac [returnEntry021_def] >> strip_tac >>
  drule_all checked_primitive_return >> simp [LET_THM] >> strip_tac >>
  `resumeCode021 (clear32_021 SOME m (regs 8 + 968w)) ex`
    by (gvs [resumeCode021_def] >> simp [clear_outside]) >>
  `readLE021 8 (clear32_021 SOME m (regs 8 + 968w)) (regs 9) = SOME hp`
    by gvs [EVAL “readLE021 8 m a”,clear32_021_def,combinTheory.UPDATE_def] >>
  mp_tac (Q.SPECL [`clear32_021 SOME m (regs 8 + 968w)`,`ex`,
     `(2 =+ (regs 2 + 16w)) ((8 =+ saved) ((1 =+ 0x661a0w) regs))`,
     `hp`,`FUNPOW Next 5 st`] checked_resume_stub) >>
  Cases_on `regs 10 = 26w` >>
  gvs [LET_THM,combinTheory.UPDATE_def,even_link] >>
  strip_tac >>
  rewrite_tac [GSYM (EVAL “3 + 5”),GSYM (EVAL “4 + 5”),FUNPOW_ADD] >>
  gvs [hostFrameL3021_def,bareStateL3021_def,resumeRegs021_def,combinTheory.UPDATE_def]);
