val locked_projection_slice = solve "vm_root_resume_projection_slice" EVAL_TAC;

fun resumeFetch pc raw len = prove(
 “!m ex regs st. vmRootResumeCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootResumeCode021_def,vmRootResumeBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val count_reload = solve "vm_root_resume_count_reload"
 (rewrite_tac [vmRootResumeEntry021_def] >>
 map_every qx_gen_tac [`m`,`ex`,`regs`,`st`,`v`] >> strip_tac >>
 drule_all (resumeFetch “0x110few:word64” “riscv$Word 0x14043683w” “4w:word64”) >> strip_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def,vmRootResumeMeta021_def] >>
 mp_tac (Q.SPECL [`s`,`8w`,`320w`,`13w`,`regs 8 + 320w`,`v:word64`] ld_frame) >>
 mp_tac (Q.SPECL [`m`,`regs 8 + 320w`,`v:word64`,`s`] alignedReadL3021) >>
 mp_tac (Q.SPEC `regs 8 + 320w` align_bits) >>
 simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x14043683w”,Run_def,write'GPR_def,
        quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val resume_preserve = prove(
 “!m ex a x. vmRootResumeCode021 m ex ==>
    (w2n a + 8 <= 0x110fe \/ 0x1110e <= w2n a) ==>
    vmRootResumeCode021 (storeLE021 SOME m a x) ex”,
 rpt gen_tac >> simp [vmRootResumeCode021_def,vmRootResumeBytes021_def] >>
 strip_tac >> disch_tac >> simp [] >>
 rpt conj_tac >> rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs [] >>
  (qpat_x_assum `a + _ = _` mp_tac ORELSE qpat_x_assum `_ = a + _` (mp_tac o SYM)) >>
  PURE_REWRITE_TAC [WORD_ADD_EQ_SUB] >> simp [] >> strip_tac >> gvs []);

val store_fetch = resumeFetch “0x11102w:word64” “riscv$Word 0x14943423w” “4w:word64”;
val capacity_store = solve "vm_root_resume_capacity_store"
 (map_every qx_gen_tac [`m`,`ex`,`regs`,`st`] >>
  DISCH_THEN (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  conj_tac
  >| [ALL_TAC, (conj_tac >- (irule resume_preserve >> simp []) >>
      drule_all store_fetch >> strip_tac >>
      fs [bareStateL3021_def,hostFrameL3021_def,vmRootResumeMeta021_def] >>
      mp_tac (Q.SPECL [`s`,`8w`,`328w`,`9w`,`regs 8 + 328w`,`regs 9`] sd_frame) >>
      simp [] >> strip_tac >>
      simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x14943423w”,asSImm12_def,Run_def,
             quiet,changed,timer_fields,mem_fields] @ updates))] >>
  drule_all store_fetch >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  mp_tac (Q.SPECL [`s`,`8w`,`328w`,`9w`,`regs 8 + 328w`,`regs 9`] sd_frame) >>
  simp [] >> strip_tac >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x14943423w”,asSImm12_def,Run_def,
         quiet,changed,timer_fields,mem_fields] @ updates) >>
  match_mp_tac store_agree >> fs []);

val increment = solve "vm_root_resume_modulo_increment"
 (map_every qx_gen_tac [`m`,`ex`,`regs`,`st`] >> strip_tac >>
  drule_all (resumeFetch “0x11106w:word64” “riscv$Word 0x00168613w” “4w:word64”) >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def,vmRootResumeMeta021_def] >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x00168613w”,Run_def,dfn'ADDI_def,
         write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
  gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val jump = solve "vm_root_resume_jump"
 (rpt gen_tac >> strip_tac >>
  drule_all (resumeFetch “0x1110aw:word64” “Half 0xa011w” “2w:word64”) >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def,vmRootResumeMeta021_def] >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xa011w”,Run_def,dfn'JAL_def,
         in32BitMode_def,curArch_def,architecture_def,branchTo_def,
         write'GPR_def,quiet,changed,timer_fields] @ updates));

val _ = solve "vm_root_resume_composed"
 (map_every qx_gen_tac [`m`,`ex`,`regs`,`st`,`v`] >>
  DISCH_THEN (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all count_reload >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(13 =+ v) regs`,`Next st`] capacity_store) >>
  fs [vmRootResumeEntry021_def,combinTheory.UPDATE_def] >> strip_tac >>
  drule_all increment >> strip_tac >>
  drule_all jump >> strip_tac >>
  `(Next st).MEM8 = st.MEM8` by simp [FUN_EQ_THM] >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  gvs [LET_THM,vmRootResumeMeta021_def,combinTheory.UPDATE_def]);

local
 val mfun = “λa:word64. if w2n a < 328 then SOME (0w:word8) else ALOOKUP vmRootResumeBytes021 a”
 val state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
   rpt gen_tac >> qexists_tac `(ARB:riscv_state) with
    <| done := F; c_PC := K pc; c_NextFetch := K NONE;
       c_gpr := K (λr. regs (w2n r));
       c_MCSR := K ((MCSR ARB) with <| mtohost := 0w;
        mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
        mstatus := (MCSR ARB).mstatus with VM := 0w;
        mie := (MCSR ARB).mie with <| STIE:=F;SSIE:=F;HTIE:=F;HSIE:=F;MTIE:=F;MSIE:=F |> |>);
       MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
   simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
in
val _ = solve "vm_root_resume_general_witness"
 (strip_assume_tac (Q.SPECL [`^mfun`,`K 0w`,`0x110few`] state) >>
  map_every qexists_tac [`^mfun`,`K T`,`K 0w`,`st`,`0w`] >>
  rewrite_tac [vmRootResumeEntry021_def] >> ASM_REWRITE_TAC [] >> EVAL_TAC)
end;
