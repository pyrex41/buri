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
 val run_root_capacity_witness = solve "vm_root_capacity_witness"
  (qx_gen_tac `n` >> qx_gen_tac `cap` >>
   map_every qexists_tac [`(14 =+ cap) ((13 =+ n) (λr:num. 0w:word64))`,
                          `ALOOKUP vmRootCapacityBytes021`,`K T`] >>
   strip_assume_tac (Q.SPECL [`ALOOKUP vmRootCapacityBytes021`,
     `(14 =+ cap) ((13 =+ n) (λr:num. 0w:word64))`,`0x110d8w`] state) >>
   map_every qexists_tac [`st`] >> simp [] >> EVAL_TAC)
 val run_root_capacity_unsigned_witness = solve "vm_root_capacity_unsigned_witness"
  (map_every qexists_tac [`(14 =+ 0x8000000000000000w) ((13 =+ 0w) (λr:num. 0w:word64))`,
                          `ALOOKUP vmRootCapacityBytes021`,`K T`] >>
   strip_assume_tac (Q.SPECL [`ALOOKUP vmRootCapacityBytes021`,
     `(14 =+ 0x8000000000000000w) ((13 =+ 0w) (λr:num. 0w:word64))`,`0x110d8w`] state) >>
   map_every qexists_tac [`st`] >> simp [] >> EVAL_TAC)
end;
