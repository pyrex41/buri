val save_heap = prove(
 “!m ex regs st. stubInput021 m ex /\ stubLayout021 (regs 9) /\
    bareStateL3021 m regs 0x66198w st ==>
   bareStateL3021 (storeLE021 SOME m (regs 9) (regs 19)) regs 0x6619cw (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (regs 9) (regs 19) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode”,
 rpt gen_tac >> strip_tac >>
 drule_all (stubFetch “0x66198w:word64” “riscv$Word 0x134b023w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def,stubLayout021_def] >>
 mp_tac (Q.SPECL [`s`,`9w`,`0w`,`19w`,`regs 9`,`regs 19`] sd_frame) >>
 simp [] >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x134b023w”,asSImm12_def,
        Run_def,quiet,changed,timer_fields,mem_fields] @ updates) >>
 match_mp_tac store_agree >> fs []);

val _ = solve "stub_call"
 (rpt gen_tac >> strip_tac >> drule_all move_vm >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(10 =+ regs 9) regs`,`Next st`] save_heap) >>
  fs [combinTheory.UPDATE_def] >> strip_tac >>
  `stubInput021 (storeLE021 SOME m (regs 9) (regs 19)) ex` by metis_tac [keep_stub] >>
  drule_all call >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  gvs [hostFrameL3021_def,combinTheory.UPDATE_def,LET_THM]);
