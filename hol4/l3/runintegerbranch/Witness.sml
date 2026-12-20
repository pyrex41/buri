local
 val state = prove(“!m regs. ?st. bareStateL3021 m regs 0x1edd2w st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1edd2w;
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
 val _ = solve "run_integer_branch_witness"
  (gen_tac >>
   strip_assume_tac (Q.SPECL [`ALOOKUP runIntegerBranchBytes021`,`regs`] state) >>
   map_every qexists_tac [`ALOOKUP runIntegerBranchBytes021`,`K T`,`st`] >>
   ASM_REWRITE_TAC [] >> EVAL_TAC)
end;
