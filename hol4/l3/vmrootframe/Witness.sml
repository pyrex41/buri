local
 val rfun = “λi:num. if i=1 then ret:word64 else if i=2 then 2048w else if i=10 then arg else 256w:word64”
 val mfun = “λa:word64. ALOOKUP vmRootFrameBytes021 a”
 val efun = “λp:word64. 32 <= w2n (p - 2016w)”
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
val _ = solve "vm_root_frame_witness"
 (rpt gen_tac >> map_every qexists_tac [`^mfun`,`^efun`,`^rfun`] >>
  strip_assume_tac (Q.SPECL [`^mfun`,`^rfun`,`0x110c0w`] state) >> qexists_tac `st` >>
  ASM_REWRITE_TAC [] >>
  simp [vmRootFrameLayout021_def] >> EVAL_TAC)
end;
