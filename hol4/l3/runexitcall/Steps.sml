val updates =
 projections “tickClock () s” [tickClock_def] [] @
 projections “incrInstret () s” [incrInstret_def] [] @
 projections “write'PC a s” [write'PC_def] [“PC”] @
 projections “write'NextFetch v s” [write'NextFetch_def] [“NextFetch”] @
 projections “write'gpr (a,n) s” [write'gpr_def] [“λs. GPR r s”];

val changed = prove(
 “(!s a. PC (write'PC a s) = a) /\
  (!s v. NextFetch (write'NextFetch v s) = v) /\
  (!s r. GPR r (write'gpr (2w,6w) s) = if r = 6w then 2w else GPR r s)”,
 simp [PC_def,write'PC_def,NextFetch_def,write'NextFetch_def,
       GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def] >> rw [] >> gvs []);
val write_reg = prove(
 “!s a n r. n <> 0w ==> GPR r (write'gpr (a,n) s) = if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);

fun exitCallFetch pc raw = prove(
 “!m ex regs st. runExitCallCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = 4w”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [runExitCallCode021_def,runExitCallBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun exitCallStep pc raw decode instr =
 let val fetch = exitCallFetch pc “riscv$Word ^raw”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “Decode ^decode”,Run_def,
           instr,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;

val exit_auipc = prove(
 “!m ex regs st. runExitCallCode021 m ex /\ bareStateL3021 m regs 0x1f760w st ==>
   bareStateL3021 m ((1 =+ 0x1c760w) regs) 0x1f764w (Next st) /\ hostFrameL3021 st (Next st)”,
 exitCallStep “0x1f760w:word64” “0xffffd097w:word32” “0xffffd097w:word32” dfn'AUIPC_def);
val exit_jalr = prove(
 “!m ex regs st. runExitCallCode021 m ex /\
    bareStateL3021 m ((1 =+ 0x1c760w) regs) 0x1f764w st ==>
   bareStateL3021 m ((1 =+ 0x1f768w) regs) 0x1c500w (Next st) /\ hostFrameL3021 st (Next st)”,
 exitCallStep “0x1f764w:word64” “0xda0080e7w:word32” “0xda0080e7w:word32” dfn'JALR_def);
