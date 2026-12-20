val sp_align = prove(
 “!sp:word64. 7w && (sp + 8w) = 7w && sp”,blastLib.BBLAST_TAC);

fun stackLoad pc ins d imm a =
 let val fetch = epiFetch pc “Half ^ins” “2w:word64”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`2w`,imm,d,a,`v`] ld_frame) >>
    mp_tac (Q.SPECL [`m`,a,`v`,`s`] alignedReadL3021) >>
    mp_tac (Q.SPEC a align_bits) >>
    simp [sp_align] >> rpt disch_tac >>
    simp ([Next_def, LET_THM, clean_fields,EVAL “DecodeRVC ^ins”,Run_def,write'GPR_def,
           quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >>
    rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val pop_link = prove(
 “!m ex regs st v. epilogueCode021 m ex /\ regs 2 && 7w = 0w /\
   readLE021 8 m (regs 2 + 8w) = SOME v /\ bareStateL3021 m regs 0x1da76w st ==>
   bareStateL3021 m ((1 =+ v) regs) 0x1da78w (Next st) /\ hostFrameL3021 st (Next st)”,
 stackLoad “0x1da76w:word64” “0x60a2w:word16” `1w` `8w` `regs 2 + 8w`);

val pop_saved = prove(
 “!m ex regs st v. epilogueCode021 m ex /\ regs 2 && 7w = 0w /\
   readLE021 8 m (regs 2) = SOME v /\ bareStateL3021 m regs 0x1da78w st ==>
   bareStateL3021 m ((8 =+ v) regs) 0x1da7aw (Next st) /\ hostFrameL3021 st (Next st)”,
 stackLoad “0x1da78w:word64” “0x6402w:word16” `8w` `0w` `regs 2`);

val adjust_sp = prove(
 “!m ex regs st. epilogueCode021 m ex /\ bareStateL3021 m regs 0x1da7aw st ==>
   bareStateL3021 m ((2 =+ (regs 2 + 16w)) regs) 0x1da7cw (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (epiFetch “0x1da7aw:word64” “Half 0x141w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def, LET_THM, clean_fields,EVAL “DecodeRVC 0x141w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val return_aligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);

val jr_link = prove(
 “!m ex regs st. epilogueCode021 m ex /\ bareStateL3021 m regs 0x1da7cw st ==>
   bareStateL3021 m regs (regs 1 && ~~~1w) (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (epiFetch “0x1da7cw:word64” “Half 0x8082w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x8082w”,Run_def,dfn'JALR_def,
        branchTo_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,return_aligned,timer_fields] @ updates));

val restore_frame = solve "restore_frame"
 (rpt gen_tac >> simp [epilogueFrame021_def] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`,`ret`] pop_link) >> simp [] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(1 =+ ret) regs`,`Next st`,`saved`] pop_saved) >>
  fs [combinTheory.UPDATE_def] >> strip_tac >>
  drule_all adjust_sp >> strip_tac >>
  drule_all jr_link >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  gvs [LET_THM,hostFrameL3021_def,combinTheory.UPDATE_def]);
