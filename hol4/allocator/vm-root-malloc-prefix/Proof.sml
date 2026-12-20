open buriL3Arity021Theory;
val _ = computeLib.add_funs [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
                             bitstringTheory.v2w_def,bitstringTheory.v2n_def,
                             asImm12_def,asImm20_def];
fun allocatorMallocFetch pc raw len = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [allocatorMallocCode021_def,allocatorMallocPrefixBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val mask_nextfetch = prove(
 “!s v. maskedL3021 s ==> maskedL3021 (write'NextFetch v s)”,
 simp [maskedL3021_def,write'NextFetch_def,MCSR_def,combinTheory.UPDATE_def]);

val _ = solve "allocator_malloc_size_comparison_step"
 (rpt gen_tac >> strip_tac >>
  drule_all (allocatorMallocFetch “0x4d664w:word64”
    “riscv$Word 0x02b56263w” “4w:word64”) >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  Cases_on `r 10 <+ r 11` >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x02b56263w”,Run_def,
         dfn'BLTU_def,asSImm12_def,in32BitMode_def,curArch_def,architecture_def,
         branchTo_def,quiet,changed,timer_fields,mask_nextfetch,
         combinTheory.UPDATE_def] @ updates) >>
  TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
       metis_tac [n2w_w2n]));
