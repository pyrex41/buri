fun runIntegerBranchFetch pc raw len = prove(
 “!m ex regs st. runIntegerBranchCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runIntegerBranchCode021_def,runIntegerBranchBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val _ = solve "run_integer_branch"
 (rpt gen_tac >> strip_tac >>
 drule_all (runIntegerBranchFetch “0x1edd2w:word64” “riscv$Word 0x36068a63w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 13 = 0w` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x36068a63w”,Run_def,
        dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));
