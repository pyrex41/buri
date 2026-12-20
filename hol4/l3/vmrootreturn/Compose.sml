val root_aligned = prove(“!sp:word64. sp && 15w = 0w ==> sp && 7w = 0w”,gen_tac >> blastLib.BBLAST_TAC);
val _ = solve "vm_root_return"
 (rpt gen_tac >> simp [vmRootReturnFrame021_def] >> strip_tac >>
  mp_tac (Q.SPEC `regs 2` root_aligned) >> simp [] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`,`ra`] pop_ra) >> fs [combinTheory.UPDATE_def] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`((1 =+ ra) regs)`,`Next (st)`,`s0`] pop_s0) >> fs [combinTheory.UPDATE_def] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`((8 =+ s0) ((1 =+ ra) regs))`,`Next (Next (st))`,`s1`] pop_s1) >> fs [combinTheory.UPDATE_def] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`((9 =+ s1) ((8 =+ s0) ((1 =+ ra) regs)))`,`Next (Next (Next (st)))`,`s2`] pop_s2) >> fs [combinTheory.UPDATE_def] >> strip_tac >>
  drule_all adjust_sp >> strip_tac >>
  drule_all jr_link >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“6”,“5”,“4”,“3”,“2”,“1”]) >>
  gvs [LET_THM,hostFrameL3021_def,combinTheory.UPDATE_def] >>
  fs [bareStateL3021_def]);
