val _ = solve "enter_witness"
 (map_every qx_gen_tac [`nargs`,`sel`] >>
  `?m ex regs. enterCode021 m ex /\ enterLayout021 (regs 2) (regs 8 + 968w) /\
               regs 10 = nargs /\ regs 11 = sel`
    by (
   map_every qexists_tac [
    `ALOOKUP enterBytes021`,
    `λa:word64. 0x1da64 <= w2n a /\ w2n a < 0x1da72`,
    `λi:num. if i = 8 then 256w else if i = 10 then nargs
            else if i = 11 then sel else 0w:word64`] >>
   EVAL_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1da64w;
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
