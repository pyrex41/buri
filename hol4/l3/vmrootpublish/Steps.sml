val qreg = prove(
 “!q:word5. (w2n q = 10 <=> q = 10w) /\ (w2n q = 13 <=> q = 13w)”,
 gen_tac >> rpt conj_tac >> eq_tac >> strip_tac >> gvs [] >> metis_tac [n2w_w2n]);
fun rootCstep pc ins =
 let val fetch = prove(
   “!m ex regs st. vmRootPublishCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
      ?s. Fetch () (clear_logs () st) = (F_Result (Half ^ins),s) /\
          bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = 2w”,
   rpt gen_tac >> strip_tac >> qexists_tac `SND (Fetch () (clear_logs () st))` >>
   imp_res_tac fetch_frame >>
   qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
   fs [vmRootPublishCode021_def,vmRootPublishBytes021_def] >>
   qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
   simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
         boolify8_n2w,clean_fields,delta_frame])
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^ins”,Run_def,
      dfn'ADDI_def,dfn'SLLI_def,dfn'ADD_def,dfn'ANDI_def,
      in32BitMode_def,curArch_def,architecture_def,write'GPR_def,
      quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def,WORD_ADD_COMM] @ updates) >>
    TRY (gen_tac >> Cases_on `r' = 0w` >> Cases_on `r' = 10w` >>
      Cases_on `r' = 13w` >> fs [qreg] >> rw [] >> gvs [qreg])
 end;
val pub_shift = solve "vm_root_publish_slli" (rootCstep “0x11116w:word64” “0x068ew:word16”);
val pub_add = solve "vm_root_publish_add" (rootCstep “0x11118w:word64” “0x9536w:word16”);
