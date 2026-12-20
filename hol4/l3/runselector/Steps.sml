fun runSelectorFetch pc raw len = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runSelectorCode021_def,runSelectorBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun runSelectorStep pc bits short =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = runSelectorFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'AUIPC_def,dfn'SLLI_def,dfn'JAL_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val runSelector_branch = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1da94w st ==>
   bareStateL3021 m regs (if regs 12 >=+ regs 11 then 0x1da9cw else 0x1da98w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runSelectorFetch “0x1da94w:word64” “riscv$Word 0x00b67463w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 12 >=+ regs 11` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x00b67463w”,Run_def,
        dfn'BGEU_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));

val runSelector_shift = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1da9cw st ==>
   bareStateL3021 m ((12 =+ (regs 11 << 2)) regs) 0x1daa0w (Next st) /\ hostFrameL3021 st (Next st)”,
 runSelectorStep “0x1da9cw:word64” “0x00259613w:word32” false);

val runSelector_auipc = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1daa0w st ==>
   bareStateL3021 m ((13 =+ 0x5daa0w) regs) 0x1daa4w (Next st) /\ hostFrameL3021 st (Next st)”,
 runSelectorStep “0x1daa0w:word64” “0x00040697w:word32” false);

val runSelector_addi = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1daa4w st ==>
   bareStateL3021 m ((13 =+ (regs 13 + 0xfffffffffffffb00w)) regs) 0x1daa8w (Next st) /\ hostFrameL3021 st (Next st)”,
 runSelectorStep “0x1daa4w:word64” “0xb0068693w:word32” false);

val runSelector_add = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1daa8w st ==>
   bareStateL3021 m ((12 =+ (regs 12 + regs 13)) regs) 0x1daaaw (Next st) /\ hostFrameL3021 st (Next st)”,
 runSelectorStep “0x1daa8w:word64” “0x9636w:word16” true);

val runSelector_jump = prove(
 “!m ex regs st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1da98w st ==>
   bareStateL3021 m regs 0x1eb1aw (Next st) /\ hostFrameL3021 st (Next st)”,
 runSelectorStep “0x1da98w:word64” “0x0820106fw:word32” false);
