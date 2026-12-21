fun errnoFetch pc raw = prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = 4w”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [allocatorSizeErrnoCallCode021_def,
     allocatorSizeErrnoCallBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val write_reg = prove(
 “!s a n r. n <> 0w ==>
    GPR r (write'gpr (a,n) s) = if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);

val nonlink_regs = prove(
 “!i:word5. !regs:num -> word64. !v:word64. i <> 1w ==>
    (if i = 0w then 0w else ((1 =+ v) regs) (w2n i)) =
    (if i = 0w then 0w else regs (w2n i))”,
 rpt gen_tac >> strip_tac >> Cases_on `i = 0w` >> fs [] >>
 `w2n i <> 1` by
   (CCONTR_TAC >> `i = n2w (w2n i)` by simp [n2w_w2n] >>
    metis_tac []) >>
 fs [combinTheory.UPDATE_def]);

val realloc_errno_auipc = prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    bareStateL3021 m regs 0x4e216w st ==>
    bareStateL3021 m ((1 =+ 0x4d216w) regs) 0x4e21aw (Next st) /\
    hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “0x4e216w:word64” “riscv$Word 0xfffff097w”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0xfffff097w”,Run_def,
        dfn'AUIPC_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
      metis_tac [n2w_w2n]) >> TRY (gvs []));

val realloc_errno_jalr = prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    regs 1 = 0x4d216w /\ bareStateL3021 m regs 0x4e21aw st ==>
    bareStateL3021 m ((1 =+ 0x4e21ew) regs) 0x4caa6w (Next st) /\
    hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “0x4e21aw:word64” “riscv$Word 0x890080e7w”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x890080e7w”,Run_def,
        dfn'JALR_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
      metis_tac [n2w_w2n]) >> TRY (gvs []));

val malloc_errno_auipc = prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    bareStateL3021 m regs 0x4d668w st ==>
    bareStateL3021 m ((1 =+ 0x4c668w) regs) 0x4d66cw (Next st) /\
    hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “0x4d668w:word64” “riscv$Word 0xfffff097w”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0xfffff097w”,Run_def,
        dfn'AUIPC_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
      metis_tac [n2w_w2n]) >> TRY (gvs []));

val malloc_errno_jalr = prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    regs 1 = 0x4c668w /\ bareStateL3021 m regs 0x4d66cw st ==>
    bareStateL3021 m ((1 =+ 0x4d670w) regs) 0x4caa6w (Next st) /\
    hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “0x4d66cw:word64” “riscv$Word 0x43e080e7w”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x43e080e7w”,Run_def,
        dfn'JALR_def,in32BitMode_def,curArch_def,architecture_def,
        branchTo_def,write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
      metis_tac [n2w_w2n]) >> TRY (gvs []));

val realloc_errno_call021 = save_thm("realloc_errno_call021",
 prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    bareStateL3021 m regs 0x4e216w st ==>
    let intermediate = Next st in
    let post = Next intermediate in
    PC intermediate = 0x4e21aw /\ PC post = 0x4caa6w /\
    bareStateL3021 m ((1 =+ 0x4e21ew) regs) 0x4caa6w post /\
    GPR 1w post = 0x4e21ew /\
    (!i. i <> 1w ==> GPR i post = GPR i st) /\
    hostFrameL3021 st post”,
 rpt gen_tac >> strip_tac >>
 drule_all realloc_errno_auipc >> strip_tac >>
 `((1 =+ 0x4d216w) regs) 1 = 0x4d216w` by
   simp [combinTheory.UPDATE_APPLY] >>
 drule_all realloc_errno_jalr >> strip_tac >>
 gvs [LET_THM,bareStateL3021_def,hostFrameL3021_def,
      combinTheory.UPDATE_APPLY,write_reg,nonlink_regs,FUN_EQ_THM] >>
 rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
 TRY (rpt strip_tac >> gvs [combinTheory.UPDATE_APPLY] >>
      metis_tac [n2w_w2n])));

val malloc_errno_call021 = save_thm("malloc_errno_call021",
 prove(
 “!m ex regs st. allocatorSizeErrnoCallCode021 m ex /\
    bareStateL3021 m regs 0x4d668w st ==>
    let intermediate = Next st in
    let post = Next intermediate in
    PC intermediate = 0x4d66cw /\ PC post = 0x4caa6w /\
    bareStateL3021 m ((1 =+ 0x4d670w) regs) 0x4caa6w post /\
    GPR 1w post = 0x4d670w /\
    (!i. i <> 1w ==> GPR i post = GPR i st) /\
    hostFrameL3021 st post”,
 rpt gen_tac >> strip_tac >>
 drule_all malloc_errno_auipc >> strip_tac >>
 `((1 =+ 0x4c668w) regs) 1 = 0x4c668w` by
   simp [combinTheory.UPDATE_APPLY] >>
 drule_all malloc_errno_jalr >> strip_tac >>
 gvs [LET_THM,bareStateL3021_def,hostFrameL3021_def,
      combinTheory.UPDATE_APPLY,write_reg,nonlink_regs,FUN_EQ_THM] >>
 rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
 TRY (rpt strip_tac >> gvs [combinTheory.UPDATE_APPLY] >>
      metis_tac [n2w_w2n])));

fun from_full_code th =
 let val body = SPEC_ALL th
     val (code,st) = dest_conj (fst (dest_imp (concl body)))
     val proj = PART_MATCH (snd o dest_imp) errno_call_code code
     val pre = mk_conj (fst (dest_imp (concl proj)),st)
     val (full,bare) = CONJ_PAIR (ASSUME pre)
     val result = GEN_ALL (DISCH pre (MP body (CONJ (MP proj full) bare)))
 in if null (hyp result) andalso (Tag.isEmpty (Thm.tag result) orelse Tag.isDisk (Thm.tag result))
    then result else raise Fail "allocator call dependencies"
 end;
val realloc_full_call = from_full_code realloc_errno_call021;
val malloc_full_call = from_full_code malloc_errno_call021;
val helper_projection = prove(
 “!m ex. allocatorSizeFullCode021 m ex ==>
   m 0x4caa6w = SOME 0x12w /\ ex 0x4caa6w /\
   m 0x4caa7w = SOME 0x85w /\ ex 0x4caa7w /\
   m 0x4caa8w = SOME 0x13w /\ ex 0x4caa8w /\
   m 0x4caa9w = SOME 0x05w /\ ex 0x4caa9w /\
   m 0x4caaaw = SOME 0xc5w /\ ex 0x4caaaw /\
   m 0x4caabw = SOME 0xf5w /\ ex 0x4caabw /\
   m 0x4caacw = SOME 0x82w /\ ex 0x4caacw /\
   m 0x4caadw = SOME 0x80w /\ ex 0x4caadw” ,
 rpt gen_tac >> strip_tac >>
 fs [allocatorSizeFullCode021_def,allocatorSizeErrnoHelperBytes021_def] >>
 EVAL_TAC);
fun errnoFetch pc raw len = prove(
 “!m ex r st. allocatorSizeFullCode021 m ex /\ bareStateL3021 m r ^pc st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
       bareStateL3021 m r ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _`
   (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 drule helper_projection >> strip_tac >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,boolify16_n2w,boolify32_n2w,clean_fields,delta_frame]);
val retAligned = prove(
 “!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,
 blastLib.BBLAST_TAC);
val writeReg = prove(
 “!s a n r. n <> 0w ==> GPR r (write'gpr (a,n) s) =
     if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);
fun errnoStep pc raw len decoded inst =
 let val fetch = errnoFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,inst,
          asSImm12_def,dfn'ADD_def,dfn'ADDI_def,dfn'JALR_def,in32BitMode_def,curArch_def,
          architecture_def,branchTo_def,write'GPR_def,quiet,changed,
          writeReg,retAligned,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r' = 0w` >> Cases_on `r' = 10w` >>
         fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;
val helper_mv = prove(
 “!m ex r st. allocatorSizeFullCode021 m ex /\ bareStateL3021 m r 0x4caa6w st ==>
   bareStateL3021 m ((10 =+ r 4) r) 0x4caa8w (Next st) /\
   hostFrameL3021 st (Next st)”,
 errnoStep “0x4caa6w:word64” “Half 0x8512w” “2w:word64”
   (EVAL “DecodeRVC 0x8512w”) dfn'ADDI_def);
val helper_addi = prove(
 “!m ex r st. allocatorSizeFullCode021 m ex /\ r 10 = r 4 /\
   bareStateL3021 m r 0x4caa8w st ==>
   bareStateL3021 m ((10 =+ r 4 - 164w) r) 0x4caacw (Next st) /\
   hostFrameL3021 st (Next st)”,
 errnoStep “0x4caa8w:word64” “riscv$Word 0xf5c50513w” “4w:word64”
   (EVAL “Decode 0xf5c50513w”) dfn'ADDI_def);
val helper_ret = prove(
 “!m ex r st. allocatorSizeFullCode021 m ex /\ r 10 = r 4 - 164w /\
   bareStateL3021 m r 0x4caacw st ==>
   bareStateL3021 m r (r 1 && ~1w) (Next st) /\
   hostFrameL3021 st (Next st)”,
 errnoStep “0x4caacw:word64” “Half 0x8082w” “2w:word64”
   (EVAL “DecodeRVC 0x8082w”) dfn'JALR_def);
val helper_three = prove(
 “!m ex r st.
   allocatorSizeFullCode021 m ex /\ bareStateL3021 m r 0x4caa6w st ==>
   let s1 = Next st in let s2 = Next s1 in let s3 = Next s2 in
   bareStateL3021 m ((10 =+ r 4 - 164w) r) (r 1 && ~1w) s3 /\
   PC s1 = 0x4caa8w /\ PC s2 = 0x4caacw /\
   PC s3 = (r 1 && ~1w) /\
   GPR 10w s3 = r 4 - 164w /\ GPR 1w s3 = r 1 /\
   hostFrameL3021 st s3 /\
   ((r 1 = 0x4e21ew ==> PC s3 = 0x4e21ew) /\
    (r 1 = 0x4d670w ==> PC s3 = 0x4d670w))”,
 rpt gen_tac >> strip_tac >>
  qabbrev_tac `s1 = Next st` >> qabbrev_tac `s2 = Next s1` >>
  qabbrev_tac `s3 = Next s2` >>
  `bareStateL3021 m ((10 =+ r 4) r) 0x4caa8w s1 /\ hostFrameL3021 st s1`
    by (unabbrev_all_tac >>
        mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`] helper_mv) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        simp [] ) >>
  `((10 =+ r 4) r) 10 = r 4` by simp [combinTheory.UPDATE_APPLY] >>
  `((10 =+ r 4) r) 4 = r 4` by simp [combinTheory.UPDATE_APPLY] >>
  `((10 =+ r 4) r) 10 = ((10 =+ r 4) r) 4`
    by simp [combinTheory.UPDATE_APPLY] >>
  `bareStateL3021 m ((10 =+ r 4 - 164w) r) 0x4caacw s2 /\ hostFrameL3021 s1 s2`
    by (mp_tac (Q.SPECL [`m`,`ex`,`(10 =+ r 4) r`,`s1`] helper_addi) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        unabbrev_all_tac >> simp [LET_THM]) >>
  `((10 =+ r 4 - 164w) r) 10 = r 4 - 164w`
    by simp [combinTheory.UPDATE_APPLY] >>
  `((10 =+ r 4 - 164w) r) 4 = r 4`
    by simp [combinTheory.UPDATE_APPLY] >>
  `((10 =+ r 4 - 164w) r) 10 = ((10 =+ r 4 - 164w) r) 4 - 164w`
    by simp [combinTheory.UPDATE_APPLY] >>
  `bareStateL3021 m ((10 =+ r 4 - 164w) r) (r 1 && ~1w) s3 /\ hostFrameL3021 s2 s3`
    by (mp_tac (Q.SPECL [`m`,`ex`,`(10 =+ r 4 - 164w) r`,`s2`] helper_ret) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        unabbrev_all_tac >> simp [combinTheory.UPDATE_APPLY]) >>
  unabbrev_all_tac >> simp [] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  gvs [hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_APPLY,
       combinTheory.UPDATE_def]);
fun call_with_helper call pc mid link = prove(
 “!m ex r st.
   allocatorSizeFullCode021 m ex /\ bareStateL3021 m r ^pc st ==>
   let s1 = Next st in let s2 = Next s1 in let s3 = Next s2 in
   let s4 = Next s3 in let s5 = Next s4 in
   PC s1 = ^mid /\ PC s2 = 0x4caa6w /\ PC s3 = 0x4caa8w /\
   PC s4 = 0x4caacw /\ PC s5 = ^link /\
   bareStateL3021 m ((10 =+ r 4 - 164w) ((1 =+ ^link) r)) ^link s5 /\
   hostFrameL3021 st s5”,
 rpt gen_tac >> strip_tac >>
 drule_all call >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,“ex:word64 -> bool”,
   “(1 =+ ^link) (r:num -> word64)”,“Next (Next (st:riscv_state))”] helper_three) >>
 impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
 simp [LET_THM,combinTheory.UPDATE_APPLY] >> strip_tac >>
 fs [hostFrameL3021_def]);
val realloc_call_path = call_with_helper realloc_full_call
 “0x4e216w:word64” “0x4e21aw:word64” “0x4e21ew:word64”;
val malloc_call_path = call_with_helper malloc_full_call
 “0x4d668w:word64” “0x4d66cw:word64” “0x4d670w:word64”;
val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected allocator helper dependency")
 [helper_three,realloc_call_path,malloc_call_path];
