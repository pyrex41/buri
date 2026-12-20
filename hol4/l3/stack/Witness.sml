val stack_example = prove(
 “stackLayout021 (λp. 16 <= w2n p) 256w 2048w 16w”,
 simp [stackLayout021_def,stackLive021_def] >>
 gen_tac >> Cases_on `16 <= w2n p` >> simp [] >>
 `p = n2w (w2n p)` by simp [] >>
 `w2n p = 0 \/ w2n p = 1 \/ w2n p = 2 \/ w2n p = 3 \/
  w2n p = 4 \/ w2n p = 5 \/ w2n p = 6 \/ w2n p = 7 \/
  w2n p = 8 \/ w2n p = 9 \/ w2n p = 10 \/ w2n p = 11 \/
  w2n p = 12 \/ w2n p = 13 \/ w2n p = 14 \/ w2n p = 15` by decide_tac >>
 qpat_x_assum `p = n2w _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> gvs []);

val stack_witness = solve "stack_witness"
 (rpt gen_tac >>
  `?m ex regs. stackCode021 m ex /\ stackLayout021 ex (regs 10) (regs 8) (regs 2) /\
     regs 1 = ret /\ regs 11 = selector /\ regs 9 = regs 10 /\
     epilogueLayout021 (regs 2 - 16w) (regs 10 + 968w) /\ epilogueCode021 m ex`
    by (
   map_every qexists_tac [
    `ALOOKUP (stackBytes021 ++ epilogueBytes021)`,
    `λp:word64. 16 <= w2n p`,
    `λi:num. if i = 1 then ret else if i = 2 then 16w else
             if i = 8 then 2048w else if i = 11 then selector else 256w:word64`] >>
   simp [stack_example] >> EVAL_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1da40w;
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
