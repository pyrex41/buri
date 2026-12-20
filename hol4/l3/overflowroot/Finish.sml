val installed_known = prove(
 “!m ex p. raiseInstall021 raiseWithProjection021 m ex /\ raiseProjectionExec021 p ==>
      ex p /\ ?b. m p = SOME b”,
 simp [raiseInstall021_def,raiseProjectionExec021_def] >> rpt strip_tac >>
 first_x_assum (mp_tac o Q.SPEC `w2n (p - raiseProjectionBase021)`) >>
 simp [] >> metis_tac []);

val overflow_root_entry_witness = solve "overflow_root_entry_witness"
 (rpt gen_tac >> strip_tac >>
  `TAKE 20 image = runPrefix021` by
   (qpat_x_assum `TAKE 56 image = _` (fn th => ONCE_REWRITE_TAC
      [GSYM (PURE_REWRITE_RULE [th] (ISPECL [“56:num”,“image:word8 list”] TAKE_DROP))]) >>
    EVAL_TAC) >>
  mp_tac (Q.SPECL [`sub`,`image`,`table`,`ret`]
    (INST [“text:word8 list” |-> “overflowText021”] joint_model)) >>
  impl_tac >- simp [] >> strip_tac >>
  `raiseEntry021 sub image table m ex regs y ret st` by
    simp [raiseEntry021_def,arithmeticDispatch021_def,messageImage021_def] >>
  qabbrev_tac `protect = λp:word64. ex p /\ ?b. m p = SOME b` >>
  `protectedKnown021 protect m /\ (!p. protect p ==> ex p)` by
    simp [Abbr`protect`,protectedKnown021_def] >>
  `overflowRootProtect021 protect (regs 9)` by
    (simp [Abbr`protect`,overflowRootProtect021_def,countBytesProtected021_def] >>
     metis_tac [installed_known]) >>
  `!p. protect p ==> helperLive021 ex (regs 8) p /\
       runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p` by
    (simp [helperLive021_def,runStackLive021_def,stackLive021_def] >> metis_tac []) >>
  map_every qexists_tac [`m`,`ex`,`regs`,`y`,`st`,`protect`] >>
  mp_tac (Q.SPECL [`sub`,`image`,`table`,`m`,`ex`,`regs`,`y`,`ret`,`st`,`protect`] overflow_root_entry) >>
  impl_tac >- simp [] >> simp [LET_THM] >> strip_tac >> gvs []);
