val root_adjust = prove(
 “!m ex regs st. vmRootFrameCode021 m ex /\ bareStateL3021 m regs 0x110c0w st ==>
   bareStateL3021 m ((2 =+ (regs 2 - 32w)) regs) 0x110c2w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >> drule_all (rootFetch “0x110c0w:word64” “Half 0x1101w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x1101w”,Run_def,dfn'ADDI_def,write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
val root_mv = prove(
 “!m ex regs st. vmRootFrameCode021 m ex /\ bareStateL3021 m regs 0x110caw st ==>
   bareStateL3021 m ((8 =+ regs 10) regs) 0x110ccw (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >> drule_all (rootFetch “0x110caw:word64” “Half 0x842aw” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x842aw”,Run_def,dfn'ADDI_def,dfn'ADD_def,write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
