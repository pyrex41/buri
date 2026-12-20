fun runExitSetupFetch pc raw len = prove(
 “!m ex regs st. runExitSetupCode m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runExitSetupCode_def,runExitSetupBytes_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun runExitSetupStep pc bits short =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = runExitSetupFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'AUIPC_def,dfn'SLLI_def,dfn'JAL_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
     qx_gen_tac `idx` >> Cases_on `idx = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val exit_setup_0 = solve "exit_setup_0"
 (runExitSetupStep “0x1f752w:word64” “0x0003a597w:word32” false);
val exit_setup_1 = solve "exit_setup_1"
 (runExitSetupStep “0x1f756w:word64” “0xcb858593w:word32” false);
val exit_setup_2 = solve "exit_setup_2"
 (runExitSetupStep “0x1f75aw:word64” “0x4669w:word16” true);
val exit_setup_3 = solve "exit_setup_3"
 (runExitSetupStep “0x1f75cw:word64” “0x4685w:word16” true);
val exit_setup_4 = solve "exit_setup_4"
 (runExitSetupStep “0x1f75ew:word64” “0x4a69w:word16” true);
