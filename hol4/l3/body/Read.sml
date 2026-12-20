val alignedReadL3021 = prove(
 “!m (a:word64) v (st:riscv_state).
    readLE021 8 m a = SOME v /\
    (!p b. m p = SOME b ==> st.MEM8 p = b) /\
    a && 7w = 0w ==>
    riscv$MEM ((63 >< 3) a) st = v”,
 rpt gen_tac >> strip_tac >>
 ‘(w2w ((63 >< 3) a:61 word):word64) << 3 = a’ by
   (qpat_x_assum ‘a && 7w = 0w’ mp_tac >> blastLib.BBLAST_TAC) >>
 fs[MEM_def,LET_THM,EVAL “readLE021 8 m a”] >>
 Cases_on ‘m a’ >> fs[] >>
 Cases_on ‘m (a + 1w)’ >> fs[] >>
 Cases_on ‘m (a + 2w)’ >> fs[] >>
 Cases_on ‘m (a + 3w)’ >> fs[] >>
 Cases_on ‘m (a + 4w)’ >> fs[] >>
 Cases_on ‘m (a + 5w)’ >> fs[] >>
 Cases_on ‘m (a + 6w)’ >> fs[] >>
 Cases_on ‘m (a + 7w)’ >> gvs[] >>
 qpat_x_assum ‘!p b. _’ (fn th => imp_res_tac th) >>
 simp[] >> blastLib.BBLAST_TAC);
