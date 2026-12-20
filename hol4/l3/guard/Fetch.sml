(* The fetch log is irrelevant to the register and host projections. *)
val delta_frame = prove(
 “!s d m regs pc t.
    (bareStateL3021 m regs pc (write'Delta d s) <=> bareStateL3021 m regs pc s) /\
    (hostFrameL3021 t (write'Delta d s) <=> hostFrameL3021 t s) /\
    Skip (write'Delta d s) = Skip s”,
 simp [bareStateL3021_def,hostFrameL3021_def,maskedL3021_def,write'Delta_def,
       PC_def,GPR_def,gpr_def,MCSR_def,NextFetch_def,Skip_def]);

val fetch_frame = prove(
 “!m regs pc st len.
    bareStateL3021 m regs pc st ==>
    bareStateL3021 m regs pc (write'Skip len (clear_logs () st)) /\
    hostFrameL3021 st (write'Skip len (clear_logs () st)) /\
    Skip (write'Skip len (clear_logs () st)) = len”,
 simp [bareStateL3021_def,hostFrameL3021_def,maskedL3021_def,write'Skip_def,
       PC_def,GPR_def,gpr_def,MCSR_def,NextFetch_def,Skip_def,
       clear_logs_def,combinTheory.UPDATE_def]);

val clean_fields = prove(
 “!s. PC (clear_logs () s) = PC s /\ MCSR (clear_logs () s) = MCSR s /\
      (clear_logs () s).MEM8 = s.MEM8 /\
      (!n. (write'Skip n s).MEM8 = s.MEM8)”,
 simp [clear_logs_def,PC_def,MCSR_def,write'Skip_def]);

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
