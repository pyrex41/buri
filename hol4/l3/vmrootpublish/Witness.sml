local
 val state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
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
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
 val fixture = “storeLE021 SOME (vmRootPriorMemory021 (ALOOKUP vmRootPublishBytes021) 0x30000w 4)
       (vmRootLiveRegs021 8 + 328w) 8w”
 fun publishWitness regs mem =
   map_every qexists_tac [regs,mem,`K T`] >>
   strip_assume_tac (Q.SPECL [mem,regs,`0x1110ew`] state) >>
   qexists_tac `st` >> ASM_REWRITE_TAC []
in
 val _ = solve "vm_root_publish_witness"
  (publishWitness `(12 =+ 5w) ((13 =+ 4w) ((10 =+ 0x30000w) ((8 =+ 0x20000w) (K 0w))))`
      `ALOOKUP vmRootPublishBytes021` >> EVAL_TAC)
 val _ = solve "vm_root_publish_live_witness"
  (publishWitness `vmRootLiveRegs021` `^fixture` >>
   simp_tac bool_ss [DECIDE “!i:num. i < 4 <=> i = 0 \/ i = 1 \/ i = 2 \/ i = 3”] >>
   rpt strip_tac >> gvs [] >> EVAL_TAC)
end;
