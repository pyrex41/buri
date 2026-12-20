val gap = solve "frame_gap"
 (rpt gen_tac >>
  `?m ex regs. fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\ regs 18 = x /\
     m (regs 8 + 16w) = NONE /\ readLE021 8 m (regs 8 + 16w) = NONE`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w (ret >>> (8 * w2n a)):word8)
                else if 24 <= w2n a /\ w2n a < 32 then SOME (w2w (y >>> (8 * (w2n a - 24))):word8)
                else ALOOKUP (jumpBytes021 sub ++ (if sub then bytesSub021 else bytesAdd021)) a`,
    `λa:word64. 32 <= w2n a`,
    `λi:num. if i = 12 then 2w else if i = 18 then x else 0w:word64`] >>
   Cases_on `sub` >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K (entry_pc021 sub);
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

val _ = solve "path_witness"
 (rpt gen_tac >>
  strip_assume_tac (Q.SPECL [`sub`,`x`,`y`,`ret`] gap) >>
  map_every qexists_tac [`m`,`ex`,`regs`,`st`] >> simp []);
