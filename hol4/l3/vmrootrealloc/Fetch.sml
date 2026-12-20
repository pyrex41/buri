val write_reg = prove(
 “!s a n r. n <> 0w ==> GPR r (write'gpr (a,n) s) = if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);

fun vmRootFetch pc raw len = prove(
 “!m ex regs st. vmRootCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootCode021_def,vmRootBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,boolify8_n2w,clean_fields,delta_frame]);

val return_aligned = prove(“!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);
fun vmRootStep pc bits =
 let val fetch = vmRootFetch pc “riscv$Word ^bits” “4w:word64”
     val decoded = EVAL “Decode ^bits”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'SLLI_def,dfn'AUIPC_def,dfn'JALR_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,write'GPR_def,quiet,changed,write_reg,return_aligned,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;
