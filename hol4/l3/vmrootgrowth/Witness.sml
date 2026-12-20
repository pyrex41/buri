local
 val state = prove(“!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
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
 val installed = prove(“vmRootGrowthCode021 (ALOOKUP vmRootGrowthBytes021) (K T)”,EVAL_TAC)
 fun growthWitness regs pc =
   map_every qexists_tac [`ALOOKUP vmRootGrowthBytes021`,`K T`,regs] >>
   strip_assume_tac (Q.SPECL [`ALOOKUP vmRootGrowthBytes021`,regs,pc] state) >>
   qexists_tac `st` >> simp [installed,combinTheory.UPDATE_APPLY]
in
 val _ = solve "vm_root_growth_witness"
   (growthWitness `(12 =+ 65w) (K 0w)` `0x110e2w`)
 val _ = solve "vm_root_growth_bounded_witness"
   (growthWitness `(12 =+ 65w) (K 64w)` `0x110e8w` >>
    simp [DECIDE “!i:num. i + 1 < 2 <=> i = 0”, DECIDE “!i:num. i < 1 <=> i = 0”,
          DECIDE “!i:num. i <= 2 <=> i = 0 \/ i = 1 \/ i = 2”] >>
    rpt strip_tac >> gvs [] >> EVAL_TAC)
end;
