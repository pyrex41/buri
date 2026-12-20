val raise_adjust = prove(
 “!m ex regs st. raiseFrameCode021 m ex /\ bareStateL3021 m regs 0x1c500w st ==>
   bareStateL3021 m ((2 =+ (regs 2 - 48w)) regs) 0x1c502w (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (raiseFetch “0x1c500w:word64” “Half 0x7179w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x7179w”,Run_def,
        dfn'ADDI_def,dfn'ADD_def,write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
val raise_save_vm = prove(
 “!m ex regs st. raiseFrameCode021 m ex /\ bareStateL3021 m regs 0x1c50aw st ==>
   bareStateL3021 m ((8 =+ regs 10) regs) 0x1c50cw (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (raiseFetch “0x1c50aw:word64” “Half 0x842aw” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x842aw”,Run_def,
        dfn'ADDI_def,dfn'ADD_def,write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >> gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
val raise_save_arg3 = prove(
 “!m ex regs st. raiseFrameCode021 m ex /\ bareStateL3021 m regs 0x1c50ew st ==>
   bareStateL3021 m ((9 =+ regs 13) regs) 0x1c510w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (raiseFetch “0x1c50ew:word64” “Half 0x84b6w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x84b6w”,Run_def,
        dfn'ADDI_def,dfn'ADD_def,write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >> gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
val raise_save_arg1 = prove(
 “!m ex regs st. raiseFrameCode021 m ex /\ bareStateL3021 m regs 0x1c510w st ==>
   bareStateL3021 m ((18 =+ regs 11) regs) 0x1c512w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (raiseFetch “0x1c510w:word64” “Half 0x892ew” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x892ew”,Run_def,
        dfn'ADDI_def,dfn'ADD_def,write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >> gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
