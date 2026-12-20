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
 val installed = prove(“vmRootResourcesCode021 (ALOOKUP vmRootResourcesBytes021) (K T)”, EVAL_TAC)
 fun start r pc =
   map_every qexists_tac [`ALOOKUP vmRootResourcesBytes021`,`K T`,r] >>
   strip_assume_tac (Q.SPECL [`ALOOKUP vmRootResourcesBytes021`,r,pc] state) >>
   qexists_tac `st` >> assume_tac installed >>
   simp [LET_THM,combinTheory.UPDATE_APPLY]
 val init = drule_all resource_init >> simp [LET_THM,combinTheory.UPDATE_APPLY] >> strip_tac
 val step = drule_all resource_step >>
    simp [LET_THM,combinTheory.UPDATE_APPLY,WORD_LO] >> strip_tac
 val six = prove(“!st. FUNPOW Next 6 st = FUNPOW Next 3 (FUNPOW Next 3 st) /\
    FUNPOW Next 8 st = FUNPOW Next 3 (FUNPOW Next 3 (FUNPOW Next 2 st))”,
    rewrite_tac [GSYM FUNPOW_ADD] >> simp [])
 val stop = prove(“vmRootStopAfter021 64w 65w 2”,
   simp [vmRootStopAfter021_def,vmRootCapacityAt021_def,
         DECIDE “!i:num. i + 1 < 2 <=> i = 0”, DECIDE “!i:num. i < 1 <=> i = 0”] >>
   rpt strip_tac >> gvs [] >> EVAL_TAC)
 val finish = rewrite_tac [six] >>
   fs [bareStateL3021_def,combinTheory.UPDATE_def] >> rw [] >> gvs []
in
 val _ = solve "vm_root_resource_init_zero_witness"
   (start `(12 =+ 65w) (K 0w)` `0x110e2w` >> init >> simp [])
 val _ = solve "vm_root_resource_safe_loop_witness"
   (start `(12 =+ 65w) (K 64w)` `0x110e8w` >> simp [stop] >> step >> step >> finish)
 val _ = solve "vm_root_resource_fallback_safe_execution"
   (start `(12 =+ 65w) (K 0w)` `0x110e2w` >> init >> step >> step >> finish)
 val _ = solve "vm_root_resource_final_double_wrap_execution"
   (start `(12 =+ 0x4000000000000001w) (K 0x4000000000000000w)` `0x110e8w` >>
    step >> step >> finish)
end;
