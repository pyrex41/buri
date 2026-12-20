open buriL3VmRootNullDraftTheory buriLunaVMRootResume021Theory;
val composed = solve "vm_root_realloc_success_composed"
 (map_every qx_gen_tac [`m`,`ex`,`r`,`st`,`v`] >>
  DISCH_THEN (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`] checked_vm_root_branch_a) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  `(Next st).MEM8 = st.MEM8` by fs [hostFrameL3021_def] >>
  mp_tac (SPECL [“m:word64 -> word8 option”,“ex:word64 -> bool”,
     “r:num -> word64”,mk_comb (“Next:riscv_state -> riscv_state”,
                                “st:riscv_state”),“v:word64”]
     checked_vm_root_resume_composed) >>
  impl_tac >- (ASM_REWRITE_TAC [vmRootResumeEntry021_def] >> metis_tac []) >>
  PURE_REWRITE_TAC [LET_THM] >>
  rewrite_tac [GSYM (EVAL “4 + 1”),FUNPOW_ADD,numLib.num_CONV “1”,FUNPOW_SUC] >> strip_tac >>
  gvs [hostFrameL3021_def,vmRootResumeMeta021_def,FUN_EQ_THM]);
local
 val witness_mem = “ALOOKUP
   ([(0x110fcw,0x1dw);(0x110fdw,0xc5w)] ++ vmRootResumeBytes021 ++
    [(0x2140w,0x40w);(0x2141w,0x00w);(0x2142w,0x00w);(0x2143w,0x00w);
     (0x2144w,0x00w);(0x2145w,0x00w);(0x2146w,0x00w);(0x2147w,0x00w)]):word64 -> word8 option”
 val witness_regs = “(8 =+ 0x2000w) ((9 =+ 128w) ((10 =+ 0x1000w) (K (0w:word64))))”
 val state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K pc; c_NextFetch := K NONE;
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
         NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
in
 val stateTh = SELECT_RULE
   (SPECL [witness_mem,witness_regs,“0x110fcw:word64”] state)
 val stateTerm = rand (concl (CONJUNCT1 stateTh))
 val _ = solve "vm_root_realloc_success_joint_witness"
  (map_every qexists_tac [`^witness_mem`,`K T`,`^witness_regs`,`^stateTerm`,`64w`] >>
   PURE_REWRITE_TAC [CONJUNCT1 stateTh,CONJUNCT2 stateTh] >> EVAL_TAC)
end;
