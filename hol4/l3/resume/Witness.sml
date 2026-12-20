val _ = solve "resume_witness"
 (rpt gen_tac >>
  `?m ex regs. resumeCode021 m ex /\ regs 9 && 7w = 0w /\
               readLE021 8 m (regs 9) = SOME hp /\ regs 10 = result /\ regs 18 = link`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w (hp >>> (8 * w2n a)):word8)
                else ALOOKUP
                  [(0x661a0w,0x83w);(0x661a1w,0xb9w);(0x661a2w,4w);(0x661a3w,0w);
                   (0x661a4w,0x69w);(0x661a5w,0x43w);
                   (0x661a6w,0xe3w);(0x661a7w,0x0ew);(0x661a8w,0x65w);(0x661a9w,0xfcw);
                   (0x661aaw,2w);(0x661abw,0x89w)] a`,
    `λa:word64. 8 <= w2n a`,
    `λi:num. if i = 10 then result else if i = 18 then link else 0w:word64`] >>
   EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x661a0w;
          c_NextFetch := K NONE;
          c_gpr := K (λr. regs (w2n r));
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w;
                mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
                mstatus := (MCSR ARB).mstatus with VM := 0w;
                mie := (MCSR ARB).mie with
                   <| STIE := F; SSIE := F; HTIE := F;
                      HSIE := F; MTIE := F; MSIE := F |> |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>`] >>
  simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
