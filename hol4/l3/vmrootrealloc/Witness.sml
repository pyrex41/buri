local
 val memory = “λa:word64. case ALOOKUP vmRootBytes021 a of SOME b => SOME b | NONE => SOME 0w”
 val code = prove(“vmRootCode021 (^memory) (K T)”, EVAL_TAC)
 val state = prove(“!m regs. ?st. bareStateL3021 m regs 0x110f0w st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x110f0w;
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
   simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
in
 val _ = solve "vm_root_realloc_call_witness"
  (rpt gen_tac >>
   strip_assume_tac (Q.SPECL [`(\a:word64. case ALOOKUP vmRootBytes021 a of SOME b => SOME b | NONE => SOME 0w)`,
     `(\i:num. if i = 9 then capacity else if i = 10 then pointer else 0w:word64)`] state) >>
   map_every qexists_tac [`(\a:word64. case ALOOKUP vmRootBytes021 a of SOME b => SOME b | NONE => SOME 0w)`,
     `K T`, `(\i:num. if i = 9 then capacity else if i = 10 then pointer else 0w:word64)`, `st`] >>
   simp [code,vmRootCode021_def,vmRootBytes021_def])
end;
