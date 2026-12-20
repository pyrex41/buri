val _ = computeLib.add_funs
 [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
  bitstringTheory.v2w_def,bitstringTheory.v2n_def,asImm12_def,asImm20_def];
val fetch_a = prove(
 “!m ex regs st. vmRootBranchA021 m ex /\ bareStateL3021 m regs 0x110fcw st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result (Half 0xc51dw),s) /\
        bareStateL3021 m regs 0x110fcw s /\ hostFrameL3021 st s /\ Skip s = 2w”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >> imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootBranchA021_def] >> qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val branch_a = solve "vm_root_branch_a"
 (rpt gen_tac >> strip_tac >> drule_all fetch_a >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >> Cases_on `regs 10 = 0w` >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xc51dw”,Run_def,
         dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
         branchTo_def,quiet,changed,timer_fields] @ updates) >>
  rw [] >> gvs []);
val fetch_b = prove(
 “!m ex regs st. vmRootBranchB021 m ex /\ bareStateL3021 m regs 0x1110cw st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result (Half 0xcd19w),s) /\
        bareStateL3021 m regs 0x1110cw s /\ hostFrameL3021 st s /\ Skip s = 2w”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >> imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootBranchB021_def] >> qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);
val branch_b = solve "vm_root_branch_b"
 (rpt gen_tac >> strip_tac >> drule_all fetch_b >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >> Cases_on `regs 10 = 0w` >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xcd19w”,Run_def,
         dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
         branchTo_def,quiet,changed,timer_fields] @ updates) >>
  rw [] >> gvs []);
val root_state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K pc;
          c_NextFetch := K NONE;
          c_gpr := K (λr. regs (w2n r));
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w;
                mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
                mstatus := (MCSR ARB).mstatus with VM := 0w;
                mie := (MCSR ARB).mie with
                   <| STIE := F; SSIE := F; HTIE := F;
                      HSIE := F; MTIE := F; MSIE := F |> |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
  simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
fun rootWitness th def pc bytes r =
 let val m = “ALOOKUP ^bytes”
 in strip_assume_tac (SPECL [m,r,pc] root_state) >>
    map_every qexists_tac [`^m`,`K T`,`^r`,`st`] >>
    mp_tac (SPECL [m,“K T:word64 -> bool”,r,“st:riscv_state”] th) >>
    impl_tac >- (asm_rewrite_tac [def] >> EVAL_TAC) >>
    strip_tac >> fs [bareStateL3021_def,def] >> EVAL_TAC
 end;
val wa = rootWitness branch_a vmRootBranchA021_def “0x110fcw:word64”
  “[(0x110fcw,0x1dw);(0x110fdw,0xc5w)]:(word64 # word8) list”;
val wb = rootWitness branch_b vmRootBranchB021_def “0x1110cw:word64”
  “[(0x1110cw,0x19w);(0x1110dw,0xcdw)]:(word64 # word8) list”;
val _ = solve "vm_root_branch_a_witness_taken" (wa “K 0w:num -> word64”);
val _ = solve "vm_root_branch_a_witness_fallthrough" (wa “K 1w:num -> word64”);
val _ = solve "vm_root_branch_b_witness_taken" (wb “K 0w:num -> word64”);
val _ = solve "vm_root_branch_b_witness_fallthrough" (wb “K 1w:num -> word64”);
