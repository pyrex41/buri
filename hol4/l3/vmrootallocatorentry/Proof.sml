val allocator_projection = solve "allocator_realloc_entry_projection" EVAL_TAC;
val allocator_code_projection = solve "allocator_realloc_code_projection"
 (rpt gen_tac >> strip_tac >> rpt strip_tac >>
  Cases_on `i = 0` >> Cases_on `i = 1` >> Cases_on `i = 2` >>
  Cases_on `i = 3` >> Cases_on `i = 4` >> Cases_on `i = 5` >>
  Cases_on `i = 6` >> Cases_on `i = 7` >>
  fs [allocatorReallocEntryCode021_def,allocatorReallocEntryBytes021_def] >> EVAL_TAC);
val write_reg = prove(
 “!s a n r. n <> 0w ==> GPR r (write'gpr (a,n) s) = if r = n then a else GPR r s”,
 rpt gen_tac >> strip_tac >> Cases_on `r = n` >> Cases_on `r = 0w` >>
 gvs [GPR_def,gpr_def,write'gpr_def,combinTheory.UPDATE_def]);
fun allocatorFetch pc raw len = prove(
 “!m ex regs st. allocatorReallocEntryCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >> qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [allocatorReallocEntryCode021_def,allocatorReallocEntryBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val return_aligned = prove(“!x:word64. ~word_bit 0 (0xFFFFFFFFFFFFFFFEw && x)”,blastLib.BBLAST_TAC);
val _ = computeLib.add_funs [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
                             bitstringTheory.v2w_def,bitstringTheory.v2n_def,
                             asImm12_def,asImm20_def];
fun allocatorStep pc bits =
 let val fetch = allocatorFetch pc “riscv$Word ^bits” “4w:word64”
     val decoded = EVAL “Decode ^bits”
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'SLLI_def,dfn'AUIPC_def,dfn'JALR_def,
           asSImm12_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,write'GPR_def,
           quiet,changed,write_reg,return_aligned,timer_fields,combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;
val allocator_auipc = prove(
 “!m ex regs st. allocatorReallocEntryCode021 m ex /\ bareStateL3021 m regs 0x4e1eew st ==>
   bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f2w (Next st) /\ hostFrameL3021 st (Next st)” ,
 allocatorStep “0x4e1eew:word64” “0x00000317w:word32”);
val allocator_jalr = prove(
 “!m ex regs st. allocatorReallocEntryCode021 m ex /\ regs 6 = 0x4e1eew /\
   bareStateL3021 m regs 0x4e1f2w st ==>
   bareStateL3021 m regs 0x4e1f6w (Next st) /\ hostFrameL3021 st (Next st)” ,
 allocatorStep “0x4e1f2w:word64” “0x00830067w:word32”);
val allocator_next2 = prove(“!s. FUNPOW Next 2 s = Next (Next s)”,
 PURE_REWRITE_TAC [numLib.num_CONV “2”,numLib.num_CONV “1”,FUNPOW] >> simp []);
val allocator_forward = solve "allocator_realloc_two_step_forwarding"
 (rpt gen_tac >> strip_tac >>
  `bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f2w (Next st) /\
   hostFrameL3021 st (Next st)` by metis_tac [allocator_auipc] >>
  `((6 =+ 0x4e1eew) regs) 6 = 0x4e1eew` by simp [combinTheory.UPDATE_APPLY] >>
  `bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f6w (Next (Next st)) /\
   hostFrameL3021 (Next st) (Next (Next st))` by metis_tac [allocator_jalr] >>
  `hostFrameL3021 st (Next (Next st))` by metis_tac [hostFrameL3021_def] >>
  rw [allocator_next2] >> fs [bareStateL3021_def,hostFrameL3021_def] >>
  simp [combinTheory.UPDATE_def,GPR_def,gpr_def]);
local
 val mem = prove(“allocatorReallocEntryCode021 (ALOOKUP allocatorReallocEntryBytes021) (K T)”,
   simp [allocatorReallocEntryCode021_def,allocatorReallocEntryBytes021_def]);
 val state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with <| done := F; c_PC := K pc; c_NextFetch := K NONE;
       c_gpr := K (λr. regs (w2n r));
       c_MCSR := K ((MCSR ARB) with
        <| mtohost := 0w; mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
           mstatus := (MCSR ARB).mstatus with VM := 0w;
           mie := (MCSR ARB).mie with <| STIE := F; SSIE := F; HTIE := F;
              HSIE := F; MTIE := F; MSIE := F |> |>);
       MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
   simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
         NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
in
 val allocator_witness = solve "allocator_realloc_entry_nonhalted_witness"
  (qexists_tac `ALOOKUP allocatorReallocEntryBytes021` >> qexists_tac `K T` >>
   qexists_tac `K (0w:word64)` >>
   strip_assume_tac (Q.SPECL [`ALOOKUP allocatorReallocEntryBytes021`,
     `K (0w:word64)`, `0x4e1eew`] state) >> qexists_tac `st` >> mp_tac mem >>
   simp [LET_THM,combinTheory.UPDATE_APPLY])
end;

(* Preserve intermediate states for the first-return proof. *)
val _ = save_thm ("checked_allocator_realloc_entry_pcs", prove(
 “!m ex regs st.
   allocatorReallocEntryCode021 m ex /\ bareStateL3021 m regs 0x4e1eew st ==>
   bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f2w (Next st) /\
   bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f6w (Next (Next st))”,
 (rpt gen_tac >> strip_tac >>
  `bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f2w (Next st)` by
    metis_tac [allocator_auipc] >>
  `((6 =+ 0x4e1eew) regs) 6 = 0x4e1eew` by simp [combinTheory.UPDATE_APPLY] >>
  `bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f6w (Next (Next st))` by
    metis_tac [allocator_jalr] >>
  simp [])));
