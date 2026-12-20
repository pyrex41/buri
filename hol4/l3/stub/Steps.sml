fun stubFetch pc raw len = prove(
 “!m ex regs st. stubInput021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [stubInput021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun stubReg fetch decoded =
 rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADD_def,
        dfn'JAL_def,branchTo_def,write'GPR_def,quiet,changed,write_reg,
        timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >>
 rw [] >> gvs [] >> metis_tac [n2w_w2n];

val move_vm = prove(
 “!m ex regs st. stubInput021 m ex /\ bareStateL3021 m regs 0x66196w st ==>
    bareStateL3021 m ((10 =+ regs 9) regs) 0x66198w (Next st) /\
    hostFrameL3021 st (Next st)”,
 stubReg (stubFetch “0x66196w:word64” “Half 0x8526w” “2w:word64”) (EVAL “DecodeRVC 0x8526w”));

val call = prove(
 “!m ex regs st. stubInput021 m ex /\ bareStateL3021 m regs 0x6619cw st ==>
    bareStateL3021 m ((1 =+ 0x661a0w) regs) 0x1da40w (Next st) /\
    hostFrameL3021 st (Next st)”,
 stubReg (stubFetch “0x6619cw:word64” “riscv$Word 0x8a5b70efw” “4w:word64”)
         (EVAL “Decode 0x8a5b70efw”));
