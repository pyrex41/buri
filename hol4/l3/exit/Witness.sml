val _ = solve "exit_witness"
 (rpt gen_tac >>
  `?m ex regs. exitCode021 sub m ex /\ exitLayout021 sub (regs 8) /\
               readLE021 8 m (regs 8) = SOME ret /\ regs 10 = result`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w (ret >>> (8 * w2n a)):word8)
                else ALOOKUP (MAP (λ(i,b). (entry_pc021 sub + i,b)) exitBytes021) a`,
    `λa:word64. 40 <= w2n a`,
    `λi:num. if i = 10 then result else 0w:word64`] >>
   Cases_on `sub` >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K (entry_pc021 sub + 254w);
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
