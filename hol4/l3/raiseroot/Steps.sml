fun raiseRootFetch pc raw len = prove(
 “!m ex regs st. raiseRootCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [raiseRootCode021_def,raiseRootBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun raiseRootStep pc bits short =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = raiseRootFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'AUIPC_def,dfn'JALR_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;
val raise_auipc = prove(
 “!m ex regs st. raiseRootCode021 m ex /\ bareStateL3021 m regs 0x1c52cw st ==>
   bareStateL3021 m ((1 =+ 0x1152cw) regs) 0x1c530w (Next st) /\ hostFrameL3021 st (Next st)”,
 raiseRootStep “0x1c52cw:word64” “0xffff5097w:word32” false);
val raise_jalr = prove(
 “!m ex regs st. raiseRootCode021 m ex /\
    bareStateL3021 m ((1 =+ 0x1152cw) regs) 0x1c530w st ==>
   bareStateL3021 m ((1 =+ 0x1c534w) regs) 0x110c0w (Next st) /\ hostFrameL3021 st (Next st)”,
 raiseRootStep “0x1c530w:word64” “0xb94080e7w:word32” false);

val raise_addi = prove(
 “!m ex regs st. raiseRootCode021 m ex /\ bareStateL3021 m regs 0x1c528w st ==>
   bareStateL3021 m ((11 =+ (regs 2 + 8w)) regs) 0x1c52aw (Next st) /\ hostFrameL3021 st (Next st)”,
 raiseRootStep “0x1c528w:word64” “0x2cw:word16” true);
val raise_mv = prove(
 “!m ex regs st. raiseRootCode021 m ex /\ bareStateL3021 m regs 0x1c52aw st ==>
   bareStateL3021 m ((10 =+ regs 8) regs) 0x1c52cw (Next st) /\ hostFrameL3021 st (Next st)”,
 raiseRootStep “0x1c52aw:word64” “0x8522w:word16” true);
