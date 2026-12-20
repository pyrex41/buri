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
 val mem = `λa:word64. if w2n a < 8 then SOME (w2w ((saved:word64) >>> (8 * w2n a)):word8)
                 else ALOOKUP raiseRootBytes021 a`
 val regs = `λi:num. if i = 8 then vm:word64 else -8w`
in
 val _ = solve "raise_root_witness"
  (rpt gen_tac >>
   strip_assume_tac (Q.SPECL [mem,regs,`0x1c528w`] state) >>
   map_every qexists_tac [regs,mem,`K T`,`st`] >>
   ASM_REWRITE_TAC [] >> EVAL_TAC >> blastLib.BBLAST_TAC)
end;
