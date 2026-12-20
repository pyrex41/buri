val raise_frame_state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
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
local
 val frameRegs = “λi:num. if i = 1 then 0x1f768w else if i = 2 then 2048w
    else if i = 10 then 256w else if i = 11 then 0x5940aw
    else if i = 12 then 26w else if i = 13 then 1w else 0w:word64”
 val frameMem = “λ(count:word64) (a:word64).
    if w2n a < 368 then SOME (w2w (count >>> (8 * (w2n a - 360))):word8)
    else ALOOKUP raiseFrameBytes021 a”
 val frameExec = “λp:word64. 40 <= w2n (p - 2008w)”
 val layout = prove(
  “raiseFrameLayout021 ^frameExec 256w 2048w”,
  simp [raiseFrameLayout021_def] >> rpt strip_tac >>
  `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7`
    by decide_tac >> gvs [] >> EVAL_TAC)
in
 val raise_frame_witness = solve "raise_frame_witness"
  (qx_gen_tac `n` >>
   map_every qexists_tac [`^frameMem n`,`^frameExec`,`^frameRegs`] >>
   strip_assume_tac (Q.SPECL [`^frameMem n`,`^frameRegs`,`0x1c500w`] raise_frame_state) >>
   qexists_tac `st` >> ASM_REWRITE_TAC [] >>
   conj_tac >- EVAL_TAC >>
   conj_tac >- (simp [] >> ACCEPT_TAC (SIMP_RULE (srw_ss()) [] layout)) >>
   EVAL_TAC >> blastLib.BBLAST_TAC)
end;
