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
