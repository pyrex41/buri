val run_cast = prove(“!v:word32. (w2w (w2w v:word64):word32) = v”,blastLib.BBLAST_TAC);
val run_read = prove(
 “!m (a:word64) (v:word32) (st:riscv_state).
    readLE021 4 m a = SOME (w2w v) /\
    (!p b. m p = SOME b ==> st.MEM8 p = b) /\
    (((2 >< 0) a:word3) = 0w \/ ((2 >< 0) a:word3) = 4w) ==>
    ((31 >< 0) (rawReadData a st):word32) = v”,
 rpt gen_tac >> strip_tac >>
 ( ‘(w2w ((63 >< 3) a:61 word):word64) << 3 = a - w2w ((2 >< 0) a:word3)’ by
      blastLib.BBLAST_TAC >>
   fs[rawReadData_def,MEM_def,LET_THM,EVAL “readLE021 4 m a”] >>
   Cases_on ‘m a’ >> fs[] >>
   Cases_on ‘m (a + 1w)’ >> fs[] >>
   Cases_on ‘m (a + 2w)’ >> fs[] >>
   Cases_on ‘m (a + 3w)’ >> gvs[] >>
   qpat_x_assum ‘!p b. _’ (fn th => imp_res_tac th) >>
   simp[] >> qpat_x_assum `w2w v = _` (mp_tac o AP_TERM “w2w:word64 -> word32”) >>
   disch_then (SUBST1_TAC o REWRITE_RULE [run_cast]) >> blastLib.BBLAST_TAC));

val run_word = prove(
 “!st a v. (MCSR st).mstatus.VM = 0w /\ GPR 12w st = a /\
    ((31 >< 0) (rawReadData a st):word32) = v ==>
    dfn'LW (14w,12w,0w) st = write'GPR (sw2sw v,14w) st”,
 rpt gen_tac >> strip_tac >>
 simp [dfn'LW_def,translateAddr_def,vmType_def,LET_THM]);

val run_align = prove(
 “!i:word64. ((2 >< 0) (0x5d5a0w + (i << 2)):word3) = 0w \/
              ((2 >< 0) (0x5d5a0w + (i << 2)):word3) = 4w”,blastLib.BBLAST_TAC);
