open buriL3VmRootGrowth021Theory;
val resource_code = prove(
 “!m ex. vmRootResourcesCode021 m ex <=> vmRootGrowthCode021 m ex”,
 rewrite_tac [vmRootResourcesCode021_def,vmRootGrowthCode021_def,
              vmRootResourcesBytes021_def,vmRootGrowthBytes021_def]);

val resource_init = solve "vm_root_resource_init"
 (PURE_REWRITE_TAC [resource_code] >> ACCEPT_TAC checked_vm_root_growth_init);

val resource_step = REWRITE_RULE [GSYM resource_code] checked_vm_root_growth_step;

val resource_iterations = solve "vm_root_resource_iterations"
 (PURE_REWRITE_TAC [resource_code,vmRootStopAfter021_def,LET_THM] >>
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `!i. i <= n ==> w2n (regs 14) * 2 ** i < 2 ** 64`
    by (rpt strip_tac >>
        mp_tac (ISPEC “vmRootCapacityAt021 (regs 14) i” w2n_lt) >>
        simp [dimword_64]) >>
  `!i. i + 1 < n ==> w2n (regs 14) * 2 ** i < w2n (regs 12)`
    by (rpt strip_tac >> `i <= n` by decide_tac >>
        qpat_x_assum `!j. j + 1 < n ==> _` (mp_tac o Q.SPEC `i`) >> simp []) >>
  `w2n (regs 12) <= w2n (regs 14) * 2 ** (n - 1)`
    by (qpat_x_assum `w2n (regs 12) <= _` mp_tac >> simp []) >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`,`n`,`w2n ((regs:num -> word64) 14)`,`w2n ((regs:num -> word64) 12)`]
                   checked_vm_root_growth_bounded) >>
  `n <> 0` by decide_tac >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> REFL_TAC) >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >-
   (Cases_on `n = 1` >- (disj1_tac >> first_assum ACCEPT_TAC) >>
    disj2_tac >> first_assum irule >> decide_tac) >>
  first_assum irule >> decide_tac);
