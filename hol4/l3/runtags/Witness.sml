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
in
 val run_tags_witness = solve "run_tags_witness"
  (gen_tac >>
   map_every qexists_tac [`ALOOKUP runTagsBytes021`,`K T`] >>
   strip_assume_tac (Q.SPECL [`ALOOKUP runTagsBytes021`,`regs`,`0x1dc34w`] state) >>
   strip_assume_tac (Q.SPECL [`ALOOKUP runTagsBytes021`,`regs`,`0x1dc56w`] state) >>
   map_every qexists_tac [`st`,`st'`] >> simp [] >> EVAL_TAC)
end;
