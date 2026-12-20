val _ = solve "ordinary_witness"
 (rpt gen_tac >> strip_tac >>
  `?m ex regs. epilogueCode021 m ex /\ epilogueFrame021 m (regs 2) (64w:word64) 0x661a0w /\
   epilogueLayout021 (regs 2) (regs 8 + 968w) /\
   regs 8 = regs 9 /\ regs 9 && 7w = 0w /\ regs 18 = entry_pc021 sub + 254w /\
   readLE021 8 m (regs 9) = SOME hp /\ resumeCode021 m ex /\
   EVERY (λp. 4 <= w2n (p - (regs 8 + 968w)))
     [0x661a0w;0x661a1w;0x661a2w;0x661a3w;0x661a4w;0x661a5w;
      0x661a6w;0x661a7w;0x661a8w;0x661a9w;0x661aaw;0x661abw] /\ regs 10 = result /\
   exitCode021 sub m ex /\ exitLayout021 sub 64w /\ readLE021 8 m 64w = SOME ret /\
   EVERY (λ(i,b). 4 <= w2n (entry_pc021 sub + i - (regs 8 + 968w))) exitBytes021 /\
   EVERY (λi. 4 <= w2n (64w + i - (regs 8 + 968w))) [0w;1w;2w;3w;4w;5w;6w;7w]`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w ((64w:word64) >>> (8 * w2n a)):word8)
                else if w2n a < 16 then SOME (w2w ((0x661a0w:word64) >>> (8 * (w2n a - 8))):word8)
                else if 64 <= w2n a /\ w2n a < 72 then SOME (w2w (ret >>> (8 * (w2n a - 64))):word8)
                else if 256 <= w2n a /\ w2n a < 264 then SOME (w2w (hp >>> (8 * (w2n a - 256))):word8)
                else ALOOKUP (epilogueBytes021 ++
                  MAP (λ(i,b). (entry_pc021 sub + i,b)) exitBytes021 ++
                  [(0x661a0w,0x83w);(0x661a1w,0xb9w);(0x661a2w,4w);(0x661a3w,0w);
                   (0x661a4w,0x69w);(0x661a5w,0x43w);
                   (0x661a6w,0xe3w);(0x661a7w,0x0ew);(0x661a8w,0x65w);(0x661a9w,0xfcw);
                   (0x661aaw,2w);(0x661abw,0x89w)]) a`,
    `λa:word64. 264 <= w2n a`,
    `λi:num. if i = 8 \/ i = 9 then 256w else if i = 10 then result else
             if i = 18 then entry_pc021 sub + 254w else 0w:word64`] >>
   Cases_on `sub` >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,`64w`,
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
  simp [ordinaryEntry021_def,returnEntry021_def,bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
