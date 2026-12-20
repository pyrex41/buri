val raise_count = prove(
 “!m ex r count. raiseFrameLayout021 ex (r 10) (r 2) /\
    readLE021 8 m (r 10 + 104w) = SOME count ==>
    readLE021 8 (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME
      (storeLE021 SOME m (r 2 - 8w) (r 1)) (r 2 - 16w) (r 8))
      (r 2 - 24w) (r 9)) (r 2 - 32w) (r 18)) (r 10 + 104w) = SOME count”,
 rpt gen_tac >> simp [raiseFrameLayout021_def] >> strip_tac >>
 qpat_x_assum `!i. i < 8 ==> _` (fn th =>
   MAP_EVERY (assume_tac o SIMP_RULE (srw_ss()) [] o C SPEC th o numSyntax.term_of_int)
      [0,1,2,3,4,5,6,7]) >>
 fs [EVAL “readLE021 8 m a”,
     SIMP_RULE (srw_ss()) [] (Q.GEN `sp` (Q.SPEC `sp - 40w` raise_keep))]);

val raise_load = prove(
 “!m ex regs st v. raiseFrameCode021 m ex /\
    (regs 10 + 104w) && 7w = 0w /\ readLE021 8 m (regs 10 + 104w) = SOME v /\
    bareStateL3021 m regs 0x1c50cw st ==>
    bareStateL3021 m ((10 =+ v) regs) 0x1c50ew (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (raiseFetch “0x1c50cw:word64” “Half 0x7528w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`10w`,`104w`,`10w`,`regs 10 + 104w`,`v:word64`] ld_frame) >>
 mp_tac (Q.SPECL [`m`,`regs 10 + 104w`,`v:word64`,`s`] alignedReadL3021) >>
 mp_tac (Q.SPEC `regs 10 + 104w` align_bits) >>
 simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x7528w”,Run_def,write'GPR_def,
        quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
