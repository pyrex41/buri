val mem_fields = prove(
 “!s mem. PC (s with MEM8 := mem) = PC s /\
    NextFetch (s with MEM8 := mem) = NextFetch s /\
    (!r. GPR r (s with MEM8 := mem) = GPR r s) /\
    Skip (s with MEM8 := mem) = Skip s /\
    (maskedL3021 (s with MEM8 := mem) <=> maskedL3021 s) /\
    MCSR (s with MEM8 := mem) = MCSR s”,
 simp [PC_def,NextFetch_def,GPR_def,gpr_def,Skip_def,maskedL3021_def,MCSR_def]);
