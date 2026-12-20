val selector_cast = prove(“!v:word32. (w2w (w2w v:word64):word32) = v”,blastLib.BBLAST_TAC);
val selector_read = prove(
 “!m (a:word64) (v:word32) (st:riscv_state).
    readLE021 4 m a = SOME (w2w v) /\
    (!p b. m p = SOME b ==> st.MEM8 p = b) /\
    a && 7w = 0w ==>
    ((31 >< 0) (riscv$MEM ((63 >< 3) a) st):word32) = v”,
 rpt gen_tac >> strip_tac >>
 ‘(w2w ((63 >< 3) a:61 word):word64) << 3 = a’ by
   (qpat_x_assum ‘a && 7w = 0w’ mp_tac >> blastLib.BBLAST_TAC) >>
 fs[MEM_def,LET_THM,EVAL “readLE021 4 m a”] >>
 Cases_on ‘m a’ >> fs[] >>
 Cases_on ‘m (a + 1w)’ >> fs[] >>
 Cases_on ‘m (a + 2w)’ >> fs[] >>
 Cases_on ‘m (a + 3w)’ >> gvs[] >>
 qpat_x_assum ‘!p b. _’ (fn th => imp_res_tac th) >>
 simp[] >> qpat_x_assum `w2w v = _` (mp_tac o AP_TERM “w2w:word64 -> word32”) >>
 disch_then (SUBST1_TAC o REWRITE_RULE [selector_cast]) >> blastLib.BBLAST_TAC);

val selector_word = prove(
 “!st a v. (MCSR st).mstatus.VM = 0w /\
    GPR 10w st + 8w = a /\ ((2 >< 0) a:word3) = 0w /\
    ((31 >< 0) (riscv$MEM ((63 >< 3) a) st):word32) = v ==>
    dfn'LW (10w,10w,8w) st = write'GPR (sw2sw v,10w) st”,
 rpt gen_tac >> strip_tac >>
 simp [dfn'LW_def,translateAddr_def,vmType_def,LET_THM,rawReadData_def]);

val selector_align = prove(
 “!i:word64. (0x60590w + (i << 4)) && 7w = 0w /\ ((2 >< 0) (0x60590w + (i << 4)):word3) = 0w”,blastLib.BBLAST_TAC);
val selector_lw = prove(
 “!m ex regs st i raw. selectorCode021 m ex /\
     bareStateL3021 m regs 0x1da5ew st /\ regs 10 = 0x60588w + (i << 4) /\
     selectorSlot021 m i raw ==>
   bareStateL3021 m ((10 =+ sw2sw raw) regs) 0x1da60w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (selectorFetch “0x1da5ew:word64” “Half 0x4508w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def,selectorSlot021_def] >>
 mp_tac (Q.SPECL [`s`,`0x60590w + (i << 4)`,`raw`] selector_word) >>
 mp_tac (Q.SPECL [`m`,`0x60590w + (i << 4)`,`raw`,`s`] selector_read) >>
 mp_tac (Q.SPEC `i` selector_align) >> simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x4508w”,Run_def,
       write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
