val _ = solve "transfer_witness"
 (rpt gen_tac >>
  `?m ex regs. transferInput021 sub m ex (regs 8) x y /\
               transferLayout021 sub (regs 8) (regs 9)`
    by (
   map_every qexists_tac [
    `λa:word64. if 16 <= w2n a /\ w2n a < 24 then SOME (w2w (x >>> (8 * (w2n a - 16))):word8)
                else if 24 <= w2n a /\ w2n a < 32 then SOME (w2w (y >>> (8 * (w2n a - 24))):word8)
                else ALOOKUP (MAP (λ(i,b). (entry_pc021 sub + i,b)) (transferBytes021 sub)) a`,
    `λa:word64. 32 <= w2n a`,
    `λi:num. if i = 9 then 256w else 0w:word64`] >>
   Cases_on `sub` >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K (entry_pc021 sub + 216w);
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
