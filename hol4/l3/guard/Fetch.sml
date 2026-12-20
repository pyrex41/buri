fun fetch_guard_tac g = (
 Cases >> rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def,entry_pc021_def]) >>
 qpat_x_assum `fullBlock021 _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [fullBlock021_def,installed021_def,bytesAdd021_def,bytesSub021_def]) >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]) g;

val entry_fetch = prove(
 “!sub m ex regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub) st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result (Half 0x4309w),s) /\
       bareStateL3021 m regs (entry_pc021 sub) s /\
       hostFrameL3021 st s /\ Skip s = 2w”,
 fetch_guard_tac);

val guard_fetch = prove(
 “!sub m ex regs st.
   fullBlock021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 2w) st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result (riscv$Word 0x660463w),s) /\
       bareStateL3021 m regs (entry_pc021 sub + 2w) s /\
       hostFrameL3021 st s /\ Skip s = 4w”,
 fetch_guard_tac);
