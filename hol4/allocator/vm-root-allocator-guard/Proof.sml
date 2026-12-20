val _ = computeLib.add_funs
 [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
  bitstringTheory.v2w_def,bitstringTheory.v2n_def,asImm12_def,asImm20_def];

fun allocatorFetch pc raw len = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [allocatorGuardCode021_def,allocatorGuardPrefixBytes021_def,
     allocatorNullDelegateBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val allocator_null_branch = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ regs 10 = 0w /\
   bareStateL3021 m regs 0x4e1f6w st ==>
   bareStateL3021 m regs 0x4e228w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e1f6w:word64” “Half 0xc90dw” “2w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 10 = 0w` >> fs [] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xc90dw”,Run_def,
        dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
        quiet,changed,timer_fields] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]) >>
 TRY (gvs []));

val allocator_null_move = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\
   bareStateL3021 m regs 0x4e228w st ==>
   bareStateL3021 m ((10 =+ regs 11) regs) 0x4e22aw (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e228w:word64” “Half 0x852ew” “2w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x852ew”,Run_def,
        dfn'ADD_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val allocator_null_auipc = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\
   bareStateL3021 m regs 0x4e22aw st ==>
   bareStateL3021 m ((6 =+ 0x4d22aw) regs) 0x4e22ew (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e22aw:word64” “riscv$Word 0xfffff317w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0xfffff317w”,Run_def,
        dfn'AUIPC_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val allocator_null_jump = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ regs 6 = 0x4d22aw /\
   bareStateL3021 m regs 0x4e22ew st ==>
   bareStateL3021 m regs 0x4d64ew (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e22ew:word64” “riscv$Word 0x42430067w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x42430067w”,Run_def,
        dfn'JALR_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]) >>
 TRY (gvs []));

val allocator_null_delegation = solve "allocator_null_delegation"
 (rpt gen_tac >> strip_tac >>
  drule_all allocator_null_branch >> strip_tac >>
  drule_all allocator_null_move >> strip_tac >>
  drule_all allocator_null_auipc >> strip_tac >>
  `((6 =+ 0x4d22aw) ((10 =+ r 11) r)) 6 = 0x4d22aw` by
    simp [combinTheory.UPDATE_APPLY] >>
  drule_all allocator_null_jump >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  qpat_x_assum `bareStateL3021 _ _ _ _` (fn th =>
    let val regs_th = List.last (CONJUNCTS
          (SIMP_RULE (srw_ss()) [bareStateL3021_def] th))
    in assume_tac th >> assume_tac (Q.SPEC `10w` regs_th) >>
       assume_tac (Q.SPEC `11w` regs_th) >> assume_tac (Q.SPEC `6w` regs_th)
    end) >>
  gvs [hostFrameL3021_def,combinTheory.UPDATE_def,
       combinTheory.UPDATE_APPLY]);

val allocatorGuardInstalledWitness021 = prove(
 “?m ex. allocatorGuardCode021 m ex”,
 qexists_tac `ALOOKUP (allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >>
 qexists_tac `K T` >>
 simp [allocatorGuardCode021_def, allocatorGuardPrefixBytes021_def,
       allocatorNullDelegateBytes021_def] >> EVAL_TAC);

val allocatorGuardNonhaltedState021 = prove(
 “!m (r:num->word64) pc. ?st:riscv_state.
   bareStateL3021 m r pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with <| done := F; c_PC := K pc; c_NextFetch := K NONE;
     c_gpr := K (λreg. r (w2n reg));
     c_MCSR := K ((MCSR ARB) with
      <| mtohost := 0w; mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
         mstatus := (MCSR ARB).mstatus with VM := 0w;
         mie := (MCSR ARB).mie with <| STIE := F; SSIE := F; HTIE := F;
            HSIE := F; MTIE := F; MSIE := F |> |>);
     MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
 simp [bareStateL3021_def, maskedL3021_def, PC_def, MCSR_def,
       NextFetch_def, GPR_def, gpr_def] >> rw [] >> simp []);

val _ = solve "allocator_guard_entry_witness"
 (qexists_tac `ALOOKUP (allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >>
  qexists_tac `K T` >>
  qexists_tac `((10 =+ 1w) (K (0w:word64)))` >>
  simp [allocatorGuardCode021_def, allocatorGuardPrefixBytes021_def,
        allocatorNullDelegateBytes021_def, combinTheory.UPDATE_def] >>
  metis_tac [allocatorGuardNonhaltedState021]);

val _ = solve "allocator_nonnull_prefix_reachability_witness"
 (qexists_tac `ALOOKUP (allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >>
  qexists_tac `K T` >>
  qexists_tac `((10 =+ 1w) ((2 =+ 0x100w) (K (0w:word64))))` >>
  simp [allocatorGuardCode021_def, allocatorGuardPrefixBytes021_def,
        allocatorNullDelegateBytes021_def, combinTheory.UPDATE_def] >>
  metis_tac [allocatorGuardNonhaltedState021]);

(* Taken/fallthrough witnesses deliberately wait on the approved nonnull-prefix
   and branch proofs; no extra stack-map premise is introduced here. *)
val _ = solve "allocator_null_branch_witness"
 (strip_assume_tac allocatorGuardInstalledWitness021 >>
  strip_assume_tac (Q.SPECL [`m`,`K (0w:word64)`,`0x4e1f6w`]
    allocatorGuardNonhaltedState021) >>
  qexists_tac `m` >> qexists_tac `ex` >> qexists_tac `K (0w:word64)` >>
  qexists_tac `st` >>
  mp_tac (Q.SPECL [`m`,`ex`,`K (0w:word64)`,`st`] allocator_null_delegation) >>
  impl_tac >- simp [] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >> simp []);
val mask_nextfetch = prove(
 “!s v. maskedL3021 s ==> maskedL3021 (write'NextFetch v s)”,
 simp [maskedL3021_def,write'NextFetch_def,MCSR_def,combinTheory.UPDATE_def]);
val _ = solve "allocator_size_guard_two_way"
 (rpt gen_tac >> strip_tac >>
  drule_all (allocatorFetch “0x4e212w:word64” “riscv$Word 0x02c5e063w” “4w:word64”) >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  Cases_on `r 11 <+ r 12` >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x02c5e063w”,Run_def,
         dfn'BLTU_def,asSImm12_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
         quiet,changed,timer_fields,mask_nextfetch,
         combinTheory.UPDATE_def] @ updates) >>
  TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]));
