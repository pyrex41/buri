val store_errno = prove(
 “!a:word64 st:riscv_state. a && 3w = 0w ==>
   rawWriteData (a,12w,4) st =
     (st with MEM8 := allocatorSizeStoreWord4_021 I st.MEM8 a 12w)”,
 rpt gen_tac >> strip_tac >>
 `(((2 >< 0) a:word3) = 0w /\
    (w2w ((63 >< 3) a:61 word):word64) << 3 = a) \/
  (((2 >< 0) a:word3) = 4w /\
    (w2w ((63 >< 3) a:61 word):word64) << 3 = a - 4w)` by
    (qpat_x_assum `a && 3w = 0w` mp_tac >> blastLib.BBLAST_TAC) >>
 pop_assum strip_assume_tac >>
 simp [rawWriteData_def,write'MEM_def,MEM_def,allocatorSizeStoreWord4_021_def] >>
 AP_THM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >>
 simp [FUN_EQ_THM,combinTheory.UPDATE_def] >> gen_tac >>
 rpt IF_CASES_TAC >> gvs [] >> blastLib.BBLAST_TAC);

val execute_errno_sw = prove(
 “!st:riscv_state src base a.
   (MCSR st).mcpuid.ArchBase = 2w /\ (MCSR st).mstatus.VM = 0w /\
   GPR base st = a /\ GPR src st = 12w /\ a && 3w = 0w ==>
   dfn'SW (base,src,0w) st =
     (st with MEM8 := allocatorSizeStoreWord4_021 I st.MEM8 a 12w)”,
 rpt gen_tac >> strip_tac >>
 simp [dfn'SW_def,in32BitMode_def,curArch_def,architecture_def,
       translateAddr_def,vmType_def,LET_THM,store_errno]);

val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected errno write dependency") [store_errno,execute_errno_sw];
open buriL3Arity021Theory;
val _ = computeLib.add_funs [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
                             bitstringTheory.v2w_def,bitstringTheory.v2n_def,
                             asImm12_def,asImm20_def];
fun errnoFetch pc pc1 lo hi raw len = prove(
 “!m regs st. m ^pc = SOME ^lo /\ m ^pc1 = SOME ^hi /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>

 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val mem_fields = prove(
 “!s mem. PC (s with MEM8 := mem) = PC s /\
    NextFetch (s with MEM8 := mem) = NextFetch s /\
    (!r. GPR r (s with MEM8 := mem) = GPR r s) /\
    Skip (s with MEM8 := mem) = Skip s /\
    (maskedL3021 (s with MEM8 := mem) <=> maskedL3021 s) /\
    MCSR (s with MEM8 := mem) = MCSR s”,
 simp [PC_def,NextFetch_def,GPR_def,gpr_def,Skip_def,maskedL3021_def,MCSR_def]);
val store_agree = prove(
 “!m mem a (v:word64). (!p b. m p = SOME b ==> mem p = b) ==>
   !p b. allocatorSizeStoreWord4_021 SOME m a v p = SOME b ==> allocatorSizeStoreWord4_021 I mem a v p = b”,
 rpt gen_tac >> strip_tac >> rpt gen_tac >>
 simp [allocatorSizeStoreWord4_021_def,combinTheory.UPDATE_def] >>
 rpt (IF_CASES_TAC >> simp []) >> metis_tac []);
val realloc_errno_step = prove(
 “!m regs st a. m 320036w = SOME 144w /\ m 320037w = SOME 193w /\
   regs 11 = a /\ regs 12 = 12w /\ a && 3w = 0w /\
   bareStateL3021 m regs 320036w st ==>
   bareStateL3021 (allocatorSizeStoreWord4_021 SOME m a 12w) regs 320038w (Next st) /\
   (Next st).MEM8 = allocatorSizeStoreWord4_021 I st.MEM8 a 12w /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode /\
   (MCSR (Next st)).mtohost = (MCSR st).mtohost”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “320036w:word64” “320037w:word64” “144w:word8” “193w:word8” “Half 49552w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (SPECL [“s:riscv_state”,“12w:word5”,“11w:word5”,“a:word64”] execute_errno_sw) >>
 impl_tac >- (fs [bareStateL3021_def] >> simp [GPR_def,gpr_def]) >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 49552w”,asSImm12_def,Run_def,
        in32BitMode_def,curArch_def,architecture_def,quiet,changed,
        timer_fields,mem_fields,combinTheory.UPDATE_def] @ updates) >>
 match_mp_tac store_agree >> fs []);

val malloc_errno_step = prove(
 “!m regs st a. m 317042w = SOME 12w /\ m 317043w = SOME 193w /\
   regs 10 = a /\ regs 11 = 12w /\ a && 3w = 0w /\
   bareStateL3021 m regs 317042w st ==>
   bareStateL3021 (allocatorSizeStoreWord4_021 SOME m a 12w) regs 317044w (Next st) /\
   (Next st).MEM8 = allocatorSizeStoreWord4_021 I st.MEM8 a 12w /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode /\
   (MCSR (Next st)).mtohost = (MCSR st).mtohost”,
 rpt gen_tac >> strip_tac >>
 drule_all (errnoFetch “317042w:word64” “317043w:word64” “12w:word8” “193w:word8” “Half 49420w” “2w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (SPECL [“s:riscv_state”,“11w:word5”,“10w:word5”,“a:word64”] execute_errno_sw) >>
 impl_tac >- (fs [bareStateL3021_def] >> simp [GPR_def,gpr_def]) >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 49420w”,asSImm12_def,Run_def,
        in32BitMode_def,curArch_def,architecture_def,quiet,changed,
        timer_fields,mem_fields,combinTheory.UPDATE_def] @ updates) >>
 match_mp_tac store_agree >> fs []);
val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected errno step dependency")
 [realloc_errno_step,malloc_errno_step];
