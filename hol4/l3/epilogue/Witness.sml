val _ = solve "return_witness"
 (rpt gen_tac >>
  `?m ex regs. epilogueCode021 m ex /\ epilogueFrame021 m (regs 2) saved ret /\
               epilogueLayout021 (regs 2) (regs 8 + 968w) /\ regs 10 = result`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w (saved >>> (8 * w2n a)):word8)
                else if w2n a < 16 then SOME (w2w (ret >>> (8 * (w2n a - 8))):word8)
                else ALOOKUP epilogueBytes021 a`,
    `λa:word64. 16 <= w2n a`,
    `λi:num. if i = 8 then 256w else if i = 10 then result else 0w:word64`] >>
   EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1da72w;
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
