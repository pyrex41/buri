val reload_hp = prove(
 “!m ex regs hp st. resumeCode021 m ex /\ regs 9 && 7w = 0w /\
   readLE021 8 m (regs 9) = SOME hp /\ bareStateL3021 m regs 0x661a0w st ==>
   bareStateL3021 m ((19 =+ hp) regs) 0x661a4w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (resumeFetch “0x661a0w:word64” “riscv$Word 0x4b983w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`9w`,`0w`,`19w`,`regs 9`,`hp`] ld_frame) >>
 mp_tac (Q.SPECL [`m`,`regs 9`,`hp`,`s`] alignedReadL3021) >>
 mp_tac (Q.SPEC `regs 9` align_bits) >>
 simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x4b983w”,Run_def,write'GPR_def,
        quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val cleared_tag = prove(
 “!m ex regs st. resumeCode021 m ex /\ bareStateL3021 m regs 0x661a4w st ==>
   bareStateL3021 m ((6 =+ 26w) regs) 0x661a6w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (resumeFetch “0x661a4w:word64” “Half 0x4369w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def, LET_THM, clean_fields,EVAL “DecodeRVC 0x4369w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val branch_cleared = prove(
 “!m ex regs st. resumeCode021 m ex /\ bareStateL3021 m regs 0x661a6w st ==>
   bareStateL3021 m regs (if regs 10 = regs 6 then 0x66182w else 0x661aaw) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (resumeFetch “0x661a6w:word64” “riscv$Word 0xfc650ee3w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 10 = regs 6` >>
 simp ([Next_def, LET_THM, clean_fields,EVAL “Decode 0xfc650ee3w”,Run_def,
        dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));

val return_aligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);

val jr_link = prove(
 “!m ex regs st. resumeCode021 m ex /\ bareStateL3021 m regs 0x661aaw st ==>
   bareStateL3021 m regs (regs 18 && ~~~1w) (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (resumeFetch “0x661aaw:word64” “Half 0x8902w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x8902w”,Run_def,dfn'JALR_def,
        branchTo_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,return_aligned,timer_fields] @ updates));

