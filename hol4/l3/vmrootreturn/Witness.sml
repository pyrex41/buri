local
 val rfun = “λi:num. if i=1 then ~~~(ra:word64) else if i=8 then ~~~s0 else if i=9 then ~~~s1 else if i=18 then ~~~s2 else 0w”
 val mfun = “λa:word64.
    if w2n a < 8 then SOME (w2w ((s2:word64) >>> (8 * w2n a)):word8)
    else if w2n a < 16 then SOME (w2w ((s1:word64) >>> (8 * (w2n a - 8))):word8)
    else if w2n a < 24 then SOME (w2w ((s0:word64) >>> (8 * (w2n a - 16))):word8)
    else if w2n a < 32 then SOME (w2w ((ra:word64) >>> (8 * (w2n a - 24))):word8)
    else ALOOKUP vmRootReturnBytes021 a”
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
val _ = solve "vm_root_return_witness"
 (rpt gen_tac >>
  strip_assume_tac (Q.SPECL [`^mfun`,`^rfun`,`0x1111ew`] state) >>
  map_every qexists_tac [`^mfun`,`K T`,`^rfun`,`st`] >>
  ASM_REWRITE_TAC [] >> EVAL_TAC >> blastLib.BBLAST_TAC)
end;
