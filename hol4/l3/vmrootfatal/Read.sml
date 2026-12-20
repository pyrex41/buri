val fatal_read = prove(
 “!m (a:word64) v (st:riscv_state).
    readLE021 8 m a = SOME v /\
    (!p b. m p = SOME b ==> st.MEM8 p = b) ==>
    rawReadData a st = v”,
 rpt gen_tac >> strip_tac >>
 ‘(w2w ((63 >< 3) a:61 word):word64) << 3 = a - w2w ((2 >< 0) a:word3)’ by blastLib.BBLAST_TAC >>
 ‘(w2w (((63 >< 3) a:61 word) + 1w):word64) << 3 = a - w2w ((2 >< 0) a:word3) + 8w’ by blastLib.BBLAST_TAC >>
 fs [EVAL “readLE021 8 m a”] >>
 Cases_on ‘m a’ >> fs[] >>
 Cases_on ‘m (a + 1w)’ >> fs[] >>
 Cases_on ‘m (a + 2w)’ >> fs[] >>
 Cases_on ‘m (a + 3w)’ >> fs[] >>
 Cases_on ‘m (a + 4w)’ >> fs[] >>
 Cases_on ‘m (a + 5w)’ >> fs[] >>
 Cases_on ‘m (a + 6w)’ >> fs[] >>
 Cases_on ‘m (a + 7w)’ >> gvs[] >>
 qpat_x_assum ‘!p b. _’ (fn th => imp_res_tac th) >>
 ‘((2 >< 0) a:word3) = 0w \/ ((2 >< 0) a:word3) = 1w \/
  ((2 >< 0) a:word3) = 2w \/ ((2 >< 0) a:word3) = 3w \/
  ((2 >< 0) a:word3) = 4w \/ ((2 >< 0) a:word3) = 5w \/
  ((2 >< 0) a:word3) = 6w \/ ((2 >< 0) a:word3) = 7w’ by blastLib.BBLAST_TAC >>
 fs [rawReadData_def,MEM_def,LET_THM] >> blastLib.BBLAST_TAC);
