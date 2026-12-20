val raise_base_align = prove(
 “!sp:word64. sp && 15w = 0w ==> raiseFrameBase021 sp && 15w = 0w”,
 gen_tac >> rewrite_tac [raiseFrameBase021_def] >> blastLib.BBLAST_TAC);

val _ = solve "raise_frame"
 (rpt gen_tac >> strip_tac >>
  drule_all raise_execution >>
  assume_tac (Q.SPECL [`m`,`r`] raise_readbacks) >>
  mp_tac (Q.SPEC `r 2` raise_base_align) >>
  fs [raiseFrameLayout021_def,LET_THM] >> rpt strip_tac >> fs []);
