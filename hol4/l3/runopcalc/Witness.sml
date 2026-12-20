local
 val state = prove(“!pc m regs. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K pc;
          c_NextFetch := K NONE;
          c_gpr := K (λr. regs (w2n r));
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w;
                mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
                mstatus := (MCSR ARB).mstatus with VM := 0w;
                mie := (MCSR ARB).mie with
                   <| STIE := F; SSIE := F; HTIE := F;
                      HSIE := F; MTIE := F; MSIE := F |> |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
  simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
in
 val _ = solve "run_op_calc_witness"
  (rpt gen_tac >>
   strip_assume_tac (Q.SPECL [`if sub then 0x1f730w else 0x1f15aw`,`ALOOKUP runOpCalcBytes021`,`regs`] state) >>
   map_every qexists_tac [`ALOOKUP runOpCalcBytes021`,`K T`,`st`] >>
   ASM_REWRITE_TAC [] >> EVAL_TAC)
end;
