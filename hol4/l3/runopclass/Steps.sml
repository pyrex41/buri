fun runOpClassFetch pc raw len = prove(
 “!m ex regs st. runOpClassCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runOpClassCode021_def,runOpClassBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun runOpClassStep pc bits short =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = runOpClassFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADDIW_def,runOpWord021_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val op_sext = solve "op_sext"
 (runOpClassStep “0x1eb56w:word64” “0x0005871bw:word32” false);

val op_li = prove(
 “!m ex regs st. runOpClassCode021 m ex /\ bareStateL3021 m regs 0x1eb5aw st ==>
   bareStateL3021 m ((15 =+ 3w) regs) 0x1eb5cw (Next st) /\ hostFrameL3021 st (Next st)”,
 runOpClassStep “0x1eb5aw:word64” “0x478dw:word16” true);

val op_branch = prove(
 “!m ex regs st. runOpClassCode021 m ex /\ bareStateL3021 m regs 0x1eb5cw st ==>
   bareStateL3021 m regs (if regs 14 = regs 15 then 0x1eb60w else 0x1edd2w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runOpClassFetch “0x1eb5cw:word64” “riscv$Word 0x26f71b63w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 14 = regs 15` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x26f71b63w”,Run_def,
        dfn'BNE_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));
