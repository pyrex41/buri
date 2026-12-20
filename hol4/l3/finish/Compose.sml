val clear_outside = prove(
 “!a p m. 4 <= w2n (p - a) ==> clear32_021 SOME m a p = m p”,
 rw [clear32_021_def,combinTheory.UPDATE_def] >> gvs []);

val _ = solve "ordinary_return"
 (rpt gen_tac >> rewrite_tac [ordinaryEntry021_def] >> strip_tac >>
  drule_all checked_return_dispatch >> simp [LET_THM] >> strip_tac >>
  `exitCode021 sub (clear32_021 SOME m (regs 8 + 968w)) ex`
    by (fs [exitCode021_def,exitBytes021_def] >> simp [clear_outside]) >>
  `readLE021 8 (clear32_021 SOME m (regs 8 + 968w)) fp = SOME ret`
    by (fs [EVAL “readLE021 8 m a”] >> simp [clear_outside]) >>
  qpat_assum `bareStateL3021 _ _ _ _` (fn th =>
    let val r = List.nth (#2 (strip_comb (concl th)),1)
    in mp_tac (Q.SPECL [`sub`,`clear32_021 SOME m (regs 8 + 968w)`,`ex`,
                       `^r`,`ret`,`FUNPOW Next 9 st`] checked_caller_return)
    end) >>
  impl_tac >- gvs [combinTheory.UPDATE_def,resumeRegs021_def] >>
  simp [LET_THM] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “6 + 9”),FUNPOW_ADD] >>
  gvs [exitRegs021_def,resumeRegs021_def,combinTheory.UPDATE_def] >>
  qpat_assum `bareStateL3021 _ _ _ (FUNPOW Next 6 _)` (fn th =>
    let val r = List.nth (#2 (strip_comb (concl th)),1)
    in simp [SIMP_RULE (srw_ss()) [bareStateL3021_def] th] >>
       qexists_tac `^r` >> ACCEPT_TAC th
    end));
