fun retagStep name off ins =
 let val fetch = prove(
  “!sub m ex regs st. retagCode021 sub m ex /\
    bareStateL3021 m regs (entry_pc021 sub + ^off) st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result (riscv$Word ^ins),s) /\
       bareStateL3021 m regs (entry_pc021 sub + ^off) s /\
       hostFrameL3021 st s /\ Skip s = 4w”,
 (Cases >> rpt gen_tac >> strip_tac >>
  qexists_tac `SND (Fetch () (clear_logs () st))` >>
  imp_res_tac fetch_frame >>
  qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def,entry_pc021_def]) >>
  fs [retagCode021_def,entry_pc021_def] >>
  qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
  simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
        boolify8_n2w,clean_fields,delta_frame]));
 in solve name
  (rpt gen_tac >> strip_tac >> imp_res_tac fetch >>
   fs [bareStateL3021_def,hostFrameL3021_def] >>
   (if name = "retag_branch" then Cases_on `regs 5 = 0w` else ALL_TAC) >>
   simp ([Next_def, LET_THM, clean_fields,EVAL “Decode ^ins”,Run_def,
          dfn'OR_def,dfn'ANDI_def,dfn'BEQ_def,branchTo_def,
          in32BitMode_def,curArch_def,architecture_def,combinTheory.UPDATE_def,
          write'GPR_def,quiet,changed,write_reg,timer_fields] @ updates) >>
   TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >>
        rw [] >> gvs [] >> metis_tac [n2w_w2n]))
 end;

val retag_or = retagStep "retag_or" “68w:word64” “0x00656533w:word32”;
val retag_mask = retagStep "retag_mask" “72w:word64” “0x00357293w:word32”;
val retag_branch = retagStep "retag_branch" “76w:word64” “0x08028663w:word32”;
