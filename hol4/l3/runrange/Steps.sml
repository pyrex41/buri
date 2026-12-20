fun runRangeFetch pc raw len = prove(
 “!m ex regs st. runRangeCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runRangeCode021_def,runRangeBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun runRangeStep pc bits =
 let val fetch = runRangeFetch pc “Half ^bits” “2w:word64”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,Run_def,dfn'ADDI_def,
           dfn'SLLI_def,dfn'ADD_def,dfn'SRLI_def,
           in32BitMode_def,curArch_def,architecture_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]
 end;

val range_one = prove(
 “!m ex regs st. runRangeCode021 m ex /\ bareStateL3021 m regs 0x1f746w st ==>
   bareStateL3021 m ((11 =+ 1w) regs) 0x1f748w (Next st) /\ hostFrameL3021 st (Next st)”,
 runRangeStep “0x1f746w:word64” “0x4585w:word16”);

val range_bias = prove(
 “!m ex regs st. runRangeCode021 m ex /\ bareStateL3021 m regs 0x1f748w st ==>
   bareStateL3021 m ((11 =+ (regs 11 << 61)) regs) 0x1f74aw (Next st) /\ hostFrameL3021 st (Next st)”,
 runRangeStep “0x1f748w:word64” “0x15f6w:word16”);

val range_sum = prove(
 “!m ex regs st. runRangeCode021 m ex /\ bareStateL3021 m regs 0x1f74aw st ==>
   bareStateL3021 m ((11 =+ (regs 11 + regs 8)) regs) 0x1f74cw (Next st) /\ hostFrameL3021 st (Next st)”,
 runRangeStep “0x1f74aw:word64” “0x95a2w:word16”);

val range_shift = prove(
 “!m ex regs st. runRangeCode021 m ex /\ bareStateL3021 m regs 0x1f74cw st ==>
   bareStateL3021 m ((11 =+ (regs 11 >>> 62)) regs) 0x1f74ew (Next st) /\ hostFrameL3021 st (Next st)”,
 runRangeStep “0x1f74cw:word64” “0x91f9w:word16”);

val range_branch = prove(
 “!m ex regs st. runRangeCode021 m ex /\ bareStateL3021 m regs 0x1f74ew st ==>
   bareStateL3021 m regs (if regs 11 = 0w then 0x1eaeaw else 0x1f752w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (runRangeFetch “0x1f74ew:word64” “riscv$Word 0xb8058e63w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 11 = 0w` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0xb8058e63w”,Run_def,
        dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));
