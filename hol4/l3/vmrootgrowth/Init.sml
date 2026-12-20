fun vmRootGrowthFetch pc raw len = prove(
 “!m ex regs st. vmRootGrowthCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootGrowthCode021_def,vmRootGrowthBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val growth_zero_test = prove(
 “!m ex regs st. vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110e2w st ==>
   bareStateL3021 m regs (if regs 14 = 0w then 0x110e4w else 0x110e8w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (vmRootGrowthFetch “0x110e2w:word64” “Half 0xe319w” “2w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 14 = 0w` >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xe319w”,Run_def,
        dfn'BNE_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,quiet,changed,timer_fields] @ updates));

val growth_default = prove(
 “!m ex regs st. vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110e4w st ==>
   bareStateL3021 m ((14 =+ 64w) regs) 0x110e8w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (vmRootGrowthFetch “0x110e4w:word64” “riscv$Word 0x04000713w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x04000713w”,Run_def,dfn'ADDI_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val vm_root_growth_init = solve "vm_root_growth_init"
 (rpt gen_tac >> strip_tac >> Cases_on `regs 14 = 0w` >>
  drule_all growth_zero_test >> simp [LET_THM] >> strip_tac >> simp [] >>
  drule_all growth_default >> strip_tac >>
  rewrite_tac [numLib.num_CONV “2”,numLib.num_CONV “1”,FUNPOW_SUC,CONJUNCT1 FUNPOW] >>
  fs [hostFrameL3021_def]);
