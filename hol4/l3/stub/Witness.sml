val _ = solve "stub_witness"
 (rpt gen_tac >>
  `?m ex regs. stubInput021 m ex /\ stubLayout021 (regs 9) /\
               regs 19 = hp /\ regs 11 = selector /\ regs 18 = link`
    by (
   map_every qexists_tac [
    `ALOOKUP [(0x66196w,0x26w);(0x66197w,0x85w);
              (0x66198w,0x23w);(0x66199w,0xb0w);(0x6619aw,0x34w);(0x6619bw,1w);
              (0x6619cw,0xefw);(0x6619dw,0x70w);(0x6619ew,0x5bw);(0x6619fw,0x8aw)]`,
    `K T`,
    `λi:num. if i = 19 then hp else if i = 11 then selector else
             if i = 18 then link else if i = 9 then 256w else 0w:word64`] >>
   EVAL_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x66196w;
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
