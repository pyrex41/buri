open buriL3Arity021Theory;
val _ = computeLib.add_funs [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
                             bitstringTheory.v2w_def,bitstringTheory.v2n_def,
                             asImm12_def,asImm20_def];

fun errnoMoveFetch pc pc1 lo hi raw len = prove(
 “!m regs st. m ^pc = SOME ^lo /\ m ^pc1 = SOME ^hi /\
   st.MEM8 ^pc = ^lo /\ st.MEM8 ^pc1 = ^hi /\
   bareStateL3021 m regs ^pc st ==>
   ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
       bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

fun errnoMoveProof fetch decoded =
 (rpt gen_tac >> strip_tac >>
  drule_all fetch >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,
         dfn'ADD_def,dfn'ADDI_def,write'GPR_def,quiet,changed,write_reg,
         timer_fields,combinTheory.UPDATE_def] @ updates) >>
  gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
  metis_tac [n2w_w2n]);

val realloc_errno_move_x11_from_x10 = prove(
 “!m regs st.
   m 0x4e21ew = SOME 0xaaw /\ m 0x4e21fw = SOME 0x85w /\
   st.MEM8 0x4e21ew = 0xaaw /\ st.MEM8 0x4e21fw = 0x85w /\
   bareStateL3021 m regs 0x4e21ew st ==>
   bareStateL3021 m ((11 =+ regs 10) regs) 0x4e220w (Next st) /\
   GPR 11w (Next st) = regs 10 /\
   (Next st).MEM8 = st.MEM8 /\ hostFrameL3021 st (Next st)” ,
 errnoMoveProof
  (errnoMoveFetch “0x4e21ew:word64” “0x4e21fw:word64” “0xaaw:word8” “0x85w:word8”
      “Half 0x85aaw” “2w:word64”)
  (EVAL “DecodeRVC 0x85aaw”));
val _ = save_thm("checked_realloc_errno_move_x11_from_x10",realloc_errno_move_x11_from_x10);

val realloc_errno_clear_x10 = prove(
 “!m regs st.
   m 0x4e220w = SOME 0x01w /\ m 0x4e221w = SOME 0x45w /\
   st.MEM8 0x4e220w = 0x01w /\ st.MEM8 0x4e221w = 0x45w /\
   bareStateL3021 m regs 0x4e220w st ==>
   bareStateL3021 m ((10 =+ 0w) regs) 0x4e222w (Next st) /\
   GPR 10w (Next st) = 0w /\
   (Next st).MEM8 = st.MEM8 /\ hostFrameL3021 st (Next st)” ,
 errnoMoveProof
  (errnoMoveFetch “0x4e220w:word64” “0x4e221w:word64” “0x01w:word8” “0x45w:word8”
      “Half 0x4501w” “2w:word64”)
  (EVAL “DecodeRVC 0x4501w”));
val _ = save_thm("checked_realloc_errno_clear_x10",realloc_errno_clear_x10);

val realloc_errno_set_x12 = prove(
 “!m regs st.
   m 0x4e222w = SOME 0x31w /\ m 0x4e223w = SOME 0x46w /\
   st.MEM8 0x4e222w = 0x31w /\ st.MEM8 0x4e223w = 0x46w /\
   bareStateL3021 m regs 0x4e222w st ==>
   bareStateL3021 m ((12 =+ 12w) regs) 0x4e224w (Next st) /\
   GPR 12w (Next st) = 12w /\
   (Next st).MEM8 = st.MEM8 /\ hostFrameL3021 st (Next st)” ,
 errnoMoveProof
  (errnoMoveFetch “0x4e222w:word64” “0x4e223w:word64” “0x31w:word8” “0x46w:word8”
      “Half 0x4631w” “2w:word64”)
  (EVAL “DecodeRVC 0x4631w”));
val _ = save_thm("checked_realloc_errno_set_x12",realloc_errno_set_x12);

val malloc_errno_set_x11 = prove(
 “!m regs st.
   m 0x4d670w = SOME 0xb1w /\ m 0x4d671w = SOME 0x45w /\
   st.MEM8 0x4d670w = 0xb1w /\ st.MEM8 0x4d671w = 0x45w /\
   bareStateL3021 m regs 0x4d670w st ==>
   bareStateL3021 m ((11 =+ 12w) regs) 0x4d672w (Next st) /\
   GPR 11w (Next st) = 12w /\
   (Next st).MEM8 = st.MEM8 /\ hostFrameL3021 st (Next st)” ,
 errnoMoveProof
  (errnoMoveFetch “0x4d670w:word64” “0x4d671w:word64” “0xb1w:word8” “0x45w:word8”
      “Half 0x45b1w” “2w:word64”)
  (EVAL “DecodeRVC 0x45b1w”));
val _ = save_thm("checked_malloc_errno_set_x11",malloc_errno_set_x11);

val malloc_errno_clear_x10 = prove(
 “!m regs st.
   m 0x4d674w = SOME 0x01w /\ m 0x4d675w = SOME 0x45w /\
   st.MEM8 0x4d674w = 0x01w /\ st.MEM8 0x4d675w = 0x45w /\
   bareStateL3021 m regs 0x4d674w st ==>
   bareStateL3021 m ((10 =+ 0w) regs) 0x4d676w (Next st) /\
   GPR 10w (Next st) = 0w /\
   (Next st).MEM8 = st.MEM8 /\ hostFrameL3021 st (Next st)” ,
 errnoMoveProof
  (errnoMoveFetch “0x4d674w:word64” “0x4d675w:word64” “0x01w:word8” “0x45w:word8”
      “Half 0x4501w” “2w:word64”)
  (EVAL “DecodeRVC 0x4501w”));
val _ = save_thm("checked_malloc_errno_clear_x10",malloc_errno_clear_x10);

val errno_store_disjoint_byte = prove(
 “!put mem a p. (!i. i < 4 ==> a + n2w i <> p) ==>
    allocatorSizeStoreWord4_021 put mem a 12w p = mem p”,
 rpt gen_tac >> strip_tac >>
 simp [allocatorSizeStoreWord4_021_def,combinTheory.UPDATE_def] >>
 rpt (IF_CASES_TAC >> fs []) >> metis_tac []);

val realloc_errno_store_sequence = prove(
 “!m regs st a.
   m 0x4e21ew = SOME 0xaaw /\ m 0x4e21fw = SOME 0x85w /\
   m 0x4e220w = SOME 0x01w /\ m 0x4e221w = SOME 0x45w /\
   m 0x4e222w = SOME 0x31w /\ m 0x4e223w = SOME 0x46w /\
   m 0x4e224w = SOME 0x90w /\ m 0x4e225w = SOME 0xc1w /\
   st.MEM8 0x4e21ew = 0xaaw /\ st.MEM8 0x4e21fw = 0x85w /\
   st.MEM8 0x4e220w = 0x01w /\ st.MEM8 0x4e221w = 0x45w /\
   st.MEM8 0x4e222w = 0x31w /\ st.MEM8 0x4e223w = 0x46w /\
   st.MEM8 0x4e224w = 0x90w /\ st.MEM8 0x4e225w = 0xc1w /\
   regs 10 = a /\ a && 3w = 0w /\ bareStateL3021 m regs 0x4e21ew st ==>
   let s1 = Next st in let s2 = Next s1 in let s3 = Next s2 in let s4 = Next s3 in
   PC s1 = 0x4e220w /\ PC s2 = 0x4e222w /\ PC s3 = 0x4e224w /\ PC s4 = 0x4e226w /\
   bareStateL3021 (allocatorSizeStoreWord4_021 SOME m a 12w)
     ((12 =+ 12w) ((10 =+ 0w) ((11 =+ regs 10) regs))) 0x4e226w s4 /\
   s1.MEM8 = st.MEM8 /\ s2.MEM8 = st.MEM8 /\ s3.MEM8 = st.MEM8 /\
   s4.MEM8 = allocatorSizeStoreWord4_021 I st.MEM8 a 12w /\
   s4.procID = st.procID /\ s4.done = st.done /\ s4.c_ExitCode = st.c_ExitCode /\
   (MCSR s4).mtohost = (MCSR st).mtohost” ,
 rpt gen_tac >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,“regs:num -> word64”,“st:riscv_state”]
               realloc_errno_move_x11_from_x10) >>
 impl_tac >- fs [] >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,“(11 =+ regs 10) (regs:num -> word64)”,
               “Next (st:riscv_state)”] realloc_errno_clear_x10) >>
 impl_tac >- fs [] >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,
               “(10 =+ 0w) ((11 =+ regs 10) (regs:num -> word64))”,
               “Next (Next (st:riscv_state))”] realloc_errno_set_x12) >>
 impl_tac >- fs [] >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,
               “(12 =+ 12w) ((10 =+ 0w) ((11 =+ regs 10) (regs:num -> word64)))”,
               “Next (Next (Next (st:riscv_state)))”,“a:word64”] realloc_errno_step) >>
 impl_tac >- fs [realloc_errno_move_x11_from_x10,realloc_errno_clear_x10,
               realloc_errno_set_x12,combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def] >> strip_tac >>
 fs [LET_THM,hostFrameL3021_def,combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def] >>
 TRY (metis_tac [bareStateL3021_def]) >> fs []);
val _ = save_thm("checked_realloc_errno_store_sequence",realloc_errno_store_sequence);

val malloc_errno_store_sequence = prove(
 “!m regs st a.
   m 0x4d670w = SOME 0xb1w /\ m 0x4d671w = SOME 0x45w /\
   m 0x4d672w = SOME 0x0cw /\ m 0x4d673w = SOME 0xc1w /\
   m 0x4d674w = SOME 0x01w /\ m 0x4d675w = SOME 0x45w /\
   st.MEM8 0x4d670w = 0xb1w /\ st.MEM8 0x4d671w = 0x45w /\
   st.MEM8 0x4d672w = 0x0cw /\ st.MEM8 0x4d673w = 0xc1w /\
   st.MEM8 0x4d674w = 0x01w /\ st.MEM8 0x4d675w = 0x45w /\
   regs 10 = a /\ a && 3w = 0w /\
   (!i. i < 4 ==> a + n2w i <> 0x4d674w /\ a + n2w i <> 0x4d675w) /\
   bareStateL3021 m regs 0x4d670w st ==>
   let s1 = Next st in let s2 = Next s1 in let s3 = Next s2 in
   PC s1 = 0x4d672w /\ PC s2 = 0x4d674w /\ PC s3 = 0x4d676w /\
   bareStateL3021 (allocatorSizeStoreWord4_021 SOME m a 12w)
     ((10 =+ 0w) ((11 =+ 12w) regs)) 0x4d676w s3 /\
   s1.MEM8 = st.MEM8 /\
   s2.MEM8 = allocatorSizeStoreWord4_021 I st.MEM8 a 12w /\
   s3.MEM8 = allocatorSizeStoreWord4_021 I st.MEM8 a 12w /\
   s3.procID = st.procID /\ s3.done = st.done /\ s3.c_ExitCode = st.c_ExitCode /\
   (MCSR s3).mtohost = (MCSR st).mtohost” ,
 rpt gen_tac >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,“regs:num -> word64”,“st:riscv_state”]
               malloc_errno_set_x11) >>
 impl_tac >- fs [] >> strip_tac >>
 mp_tac (SPECL [“m:word64 -> word8 option”,“(11 =+ 12w) (regs:num -> word64)”,
               “Next (st:riscv_state)”,“a:word64”] malloc_errno_step) >>
 impl_tac >- fs [combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def] >> strip_tac >>
 `((allocatorSizeStoreWord4_021 I st.MEM8 a 12w) 0x4d674w = st.MEM8 0x4d674w) /\
   ((allocatorSizeStoreWord4_021 I st.MEM8 a 12w) 0x4d675w = st.MEM8 0x4d675w)` by
   (conj_tac >> match_mp_tac errno_store_disjoint_byte >> metis_tac []) >>
 `((Next (Next st)).MEM8 0x4d674w = 0x01w) /\
   ((Next (Next st)).MEM8 0x4d675w = 0x45w)` by
   fs [allocatorSizeStoreWord4_021_def,combinTheory.UPDATE_def] >>
 `allocatorSizeStoreWord4_021 SOME m a 12w 0x4d674w = m 0x4d674w` by
   (match_mp_tac errno_store_disjoint_byte >> metis_tac []) >>
 `allocatorSizeStoreWord4_021 SOME m a 12w 0x4d675w = m 0x4d675w` by
   (match_mp_tac errno_store_disjoint_byte >> metis_tac []) >>
 fs [] >>
 mp_tac (SPECL [“(allocatorSizeStoreWord4_021 SOME m a 12w):word64 -> word8 option”,
               “(11 =+ 12w) (regs:num -> word64)”,
               “Next (Next (st:riscv_state))”] malloc_errno_clear_x10) >>
 impl_tac >- fs [allocatorSizeStoreWord4_021_def,combinTheory.UPDATE_def] >> strip_tac >>
 fs [LET_THM,hostFrameL3021_def,combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def] >>
 TRY (metis_tac [bareStateL3021_def]) >> fs []);
val _ = save_thm("checked_malloc_errno_store_sequence",malloc_errno_store_sequence);

val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected errno move/store dependency")
 [realloc_errno_move_x11_from_x10,realloc_errno_clear_x10,realloc_errno_set_x12,
  malloc_errno_set_x11,malloc_errno_clear_x10,realloc_errno_store_sequence,
  malloc_errno_store_sequence];
