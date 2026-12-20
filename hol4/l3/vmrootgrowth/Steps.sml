fun growthStep pc bits short instr =
 let val (raw,len,decoded) =
       if short then (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
       else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = vmRootGrowthFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'SLLI_def,dfn'BNE_def,dfn'BLTU_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,
           combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;

val mv_tac = growthStep “0x110e8w:word64” “0x84baw:word16” true dfn'ADD_def;
val growth_mv = prove(
 “!m ex regs st. vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110e8w st ==>
   bareStateL3021 m ((9 =+ regs 14) regs) 0x110eaw (Next st) /\ hostFrameL3021 st (Next st)”,
 mv_tac);
val slli_tac = growthStep “0x110eaw:word64” “0x0706w:word16” true dfn'SLLI_def;
val growth_slli = prove(
 “!m ex regs st. vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110eaw st ==>
   bareStateL3021 m ((14 =+ (regs 14 << 1)) regs) 0x110ecw (Next st) /\ hostFrameL3021 st (Next st)”,
 slli_tac);
val growth_bltu = prove(
 “!m ex regs st. vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110ecw st ==>
   bareStateL3021 m regs (if regs 9 <+ regs 12 then 0x110e8w else 0x110f0w) (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (vmRootGrowthFetch “0x110ecw:word64” “riscv$Word 0xfec4eee3w” “4w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >> Cases_on `regs 9 <+ regs 12` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0xfec4eee3w”,Run_def,
        dfn'BLTU_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
        quiet,changed,timer_fields] @ updates));
