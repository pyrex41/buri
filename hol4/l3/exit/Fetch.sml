fun exitFetch off raw len = prove(
 “!sub m ex regs st. exitCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + ^off) st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs (entry_pc021 sub + ^off) s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 Cases >> rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def,entry_pc021_def]) >>
 fs [exitCode021_def,exitBytes021_def,entry_pc021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
