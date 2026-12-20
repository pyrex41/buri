val mem_fields = prove(
 “!s mem. PC (s with MEM8 := mem) = PC s /\
    NextFetch (s with MEM8 := mem) = NextFetch s /\
    (!r. GPR r (s with MEM8 := mem) = GPR r s) /\
    Skip (s with MEM8 := mem) = Skip s /\
    (maskedL3021 (s with MEM8 := mem) <=> maskedL3021 s) /\
    MCSR (s with MEM8 := mem) = MCSR s”,
 simp [PC_def,NextFetch_def,GPR_def,gpr_def,Skip_def,maskedL3021_def,MCSR_def]);

fun storeStep name ins d imm =
 let val small = type_of ins = “:word16”
     val (raw,len,decoded) =
       if small then (“Half ^ins”,“2w:word64”,EVAL “DecodeRVC ^ins”)
       else (“riscv$Word ^ins”,“4w:word64”,EVAL “Decode ^ins”)
     val fetch = storeFetch name raw len
     val args = storeArgs name
     val disp = List.nth(args,4)
     val src = List.nth(args,3)
 in solve name
   (rewrite_tac [publicationStep021_def] >> rpt gen_tac >> strip_tac >>
    drule_all fetch >> strip_tac >> imp_res_tac store_align >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (Q.SPECL [`s`,`9w`,imm,d,`regs 9 + ^disp`,`regs ^src`] sd_frame) >>
    simp [] >> strip_tac >>
    simp ([Next_def,LET_THM,clean_fields,decoded,asSImm12_def,Run_def,quiet,changed,
           timer_fields,reserve,mem_fields] @ updates) >>
    match_mp_tac store_agree >> fs [])
 end;

val _ = storeStep "store_frame" “0xe880w:word16” `8w` `16w`;
val _ = storeStep "store_top" “0xec94w:word16” `13w` `24w`;
val _ = storeStep "store_first" “0x0214bc23w:word32” `1w` `56w`;
val _ = storeStep "store_second" “0x0414b023w:word32” `1w` `64w`;
