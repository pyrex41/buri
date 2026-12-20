val sp_align = prove(
 “!sp:word64.
  7w && (sp + 24w) = 7w && sp /\ 7w && (sp + 16w) = 7w && sp /\
  7w && (sp + 8w) = 7w && sp”,
 gen_tac >> rpt conj_tac >> blastLib.BBLAST_TAC);
fun stackLoad pc ins d imm a =
 let val fetch = rootFetch pc “Half ^ins” “2w:word64”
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
val pop_ra = prove(
 “!m ex regs st v. vmRootReturnCode021 m ex /\ regs 2 && 7w = 0w /\
   readLE021 8 m (regs 2 + 24w) = SOME v /\ bareStateL3021 m regs 0x1111ew st ==>
   bareStateL3021 m ((1 =+ v) regs) 0x11120w (Next st) /\ hostFrameL3021 st (Next st)”,
 stackLoad “0x1111ew:word64” “0x60e2w:word16” `1w` `24w` `regs 2 + 24w`);
val pop_s0 = prove(
 “!m ex regs st v. vmRootReturnCode021 m ex /\ regs 2 && 7w = 0w /\
   readLE021 8 m (regs 2 + 16w) = SOME v /\ bareStateL3021 m regs 0x11120w st ==>
   bareStateL3021 m ((8 =+ v) regs) 0x11122w (Next st) /\ hostFrameL3021 st (Next st)”,
 stackLoad “0x11120w:word64” “0x6442w:word16” `8w` `16w` `regs 2 + 16w`);
val pop_s1 = prove(
 “!m ex regs st v. vmRootReturnCode021 m ex /\ regs 2 && 7w = 0w /\
   readLE021 8 m (regs 2 + 8w) = SOME v /\ bareStateL3021 m regs 0x11122w st ==>
   bareStateL3021 m ((9 =+ v) regs) 0x11124w (Next st) /\ hostFrameL3021 st (Next st)”,
 stackLoad “0x11122w:word64” “0x64a2w:word16” `9w` `8w` `regs 2 + 8w`);
val pop_s2 = prove(
 “!m ex regs st v. vmRootReturnCode021 m ex /\ regs 2 && 7w = 0w /\
   readLE021 8 m (regs 2 + 0w) = SOME v /\ bareStateL3021 m regs 0x11124w st ==>
   bareStateL3021 m ((18 =+ v) regs) 0x11126w (Next st) /\ hostFrameL3021 st (Next st)”,
 stackLoad “0x11124w:word64” “0x6902w:word16” `18w` `0w` `regs 2 + 0w`);

val adjust_sp = prove(
 “!m ex regs st. vmRootReturnCode021 m ex /\ bareStateL3021 m regs 0x11126w st ==>
   bareStateL3021 m ((2 =+ (regs 2 + 32w)) regs) 0x11128w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (rootFetch “0x11126w:word64” “Half 0x6105w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def, LET_THM, clean_fields,EVAL “DecodeRVC 0x6105w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val return_aligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);

val jr_link = prove(
 “!m ex regs st. vmRootReturnCode021 m ex /\ bareStateL3021 m regs 0x11128w st ==>
   bareStateL3021 m regs (regs 1 && ~~~1w) (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (rootFetch “0x11128w:word64” “Half 0x8082w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x8082w”,Run_def,dfn'JALR_def,
        branchTo_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,return_aligned,timer_fields] @ updates));
