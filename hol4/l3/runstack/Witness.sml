val run_stack_example = prove(
 “runStackLayout021 (λp. 176 <= w2n p) 256w 2048w 176w”,
 simp [runStackLayout021_def,runStackLive021_def,stackLive021_def] >>
 gen_tac >> Cases_on `176 <= w2n p` >> simp [] >>
 simp [word_add_def,w2n_n2w,dimword_64] >>
 decide_tac);

val _ = solve "run_stack_witness"
 (rpt gen_tac >>
  `?m ex regs. runStackCode021 m ex /\ runLimitCode021 m ex /\
   runStackLayout021 ex (regs 10) 2048w (regs 2) /\ regs 2 && 15w = 0w /\
   regs 1 = 0x1da72w /\ regs 11 = selector /\ regs 8 = regs 10 /\ regs 9 = regs 10 /\
   epilogueFrame021 m (regs 2) 2048w ret /\ epilogueCode021 m ex /\
   epilogueLayout021 (regs 2) (regs 10 + 968w)`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 184 then SOME (w2w ((2048w:word64) >>> (8 * (w2n a - 176))):word8)
                else if w2n a < 192 then SOME (w2w (ret >>> (8 * (w2n a - 184))):word8)
                else ALOOKUP (runStackBytes021 ++ epilogueBytes021 ++
                 [(0x1da90w,0x13w);(0x1da91w,0x06w);(0x1da92w,0x40w);(0x1da93w,0x09w)]) a`,
    `λp:word64. 176 <= w2n p`,
    `λi:num. if i = 1 then 0x1da72w else if i = 2 then 176w else
             if i = 11 then selector else 256w:word64`] >>
   simp [run_stack_example] >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1da80w;
          c_NextFetch := K NONE;
          c_gpr := K (λr. regs (w2n r));
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w;
                mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
                mstatus := (MCSR ARB).mstatus with VM := 0w;
                mie := (MCSR ARB).mie with
                   <| STIE := F; SSIE := F; HTIE := F;
                      HSIE := F; MTIE := F; MSIE := F |> |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>`,`2048w`] >>
  simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
