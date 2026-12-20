val runSelector_lw = prove(
 “!m ex regs st i raw. runSelectorCode021 m ex /\
     bareStateL3021 m regs 0x1daaaw st /\ regs 12 = 0x5d5a0w + (i << 2) /\
     runSlot021 m i raw ==>
   bareStateL3021 m ((14 =+ sw2sw raw) regs) 0x1daacw (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runSelectorFetch “0x1daaaw:word64” “Half 0x4218w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def,runSlot021_def] >>
 mp_tac (Q.SPECL [`s`,`0x5d5a0w + (i << 2)`,`raw`] run_word) >>
 mp_tac (Q.SPECL [`m`,`0x5d5a0w + (i << 2)`,`raw`,`s`] run_read) >>
 mp_tac (Q.SPEC `i` run_align) >> simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x4218w”,Run_def,
       write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
