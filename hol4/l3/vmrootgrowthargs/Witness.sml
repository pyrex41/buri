val safe_input = solve "vm_root_growth_args_safe_input"
 (rpt gen_tac >> strip_tac >> simp [vmRootSafeInput021_def] >>
  conj_tac
  >- (rpt conj_tac
      >- (CCONTR_TAC >> fs [w2n_eq_0])
      >- (`w2n cap + 1 <= 2 ** 60` by Omega.OMEGA_TAC >>
          `2 ** 60 < 2 ** 64` by EVAL_TAC >>
          `w2n cap + 1 < 2 ** 64` by decide_tac >>
          `w2n (n2w (w2n cap + 1):word64) = w2n cap + 1` by
            (rw [w2n_n2w] >> EVAL_TAC >> fs [LESS_MOD]) >> Omega.OMEGA_TAC)
      >- (rpt strip_tac >>
          Cases_on `j = 0` >> fs [EXP] >>
          Cases_on `j = 1` >> fs [EXP] >>
          Cases_on `j = 2` >> fs [EXP] >> Omega.OMEGA_TAC))
  >- (simp [vmRootSafeInput021_def] >>
      rpt strip_tac >> Cases_on `j = 0` >> fs [EXP] >>
      Cases_on `j = 1` >> fs [EXP] >> EVAL_TAC));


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
 val installed = prove(
   “vmRootResourcesCode021 vmRootImageMem021 vmRootImageExec021 /\
     vmRootCode021 vmRootImageMem021 vmRootImageExec021”,
   conj_tac >- EVAL_TAC >> metis_tac [checked_vm_root_image_witness])
in
 val _ = solve "vm_root_growth_args_fallback_witness"
   (qexists_tac `vmRootImageMem021` >> qexists_tac `vmRootImageExec021` >>
    qexists_tac `((14 =+ 0w) ((12 =+ 1w) (K (0w:word64))))` >>
    strip_assume_tac (Q.SPECL [`vmRootImageMem021`,
      `((14 =+ 0w) ((12 =+ 1w) (K (0w:word64))))`, `0x110e2w`] state) >>
    qexists_tac `st` >> mp_tac installed >>
    simp [LET_THM,combinTheory.UPDATE_APPLY])
 val _ = solve "vm_root_growth_args_positive_witness"
   (qexists_tac `vmRootImageMem021` >> qexists_tac `vmRootImageExec021` >>
    qexists_tac `((14 =+ 1w) ((12 =+ 2w) (K (0w:word64))))` >>
    strip_assume_tac (Q.SPECL [`vmRootImageMem021`,
      `((14 =+ 1w) ((12 =+ 2w) (K (0w:word64))))`, `0x110e2w`] state) >>
    qexists_tac `st` >> mp_tac installed >>
    simp [LET_THM,combinTheory.UPDATE_APPLY])
end;
