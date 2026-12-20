val resource_equal = solve "vm_root_resource_equal_capacity"
 (simp [vmRootStopAfter021_def,vmRootCapacityAt021_def]);
val resource_zero = solve "vm_root_resource_zero_target"
 (simp [vmRootStopAfter021_def,vmRootCapacityAt021_def]);
val resource_stuck = solve "vm_root_resource_zero_capacity_positive_target"
 (simp [vmRootStopAfter021_def,vmRootCapacityAt021_def,w2n_eq_0]);
val resource_high = prove(
 “!i. w2n (vmRootCapacityAt021 0x8000000000000000w i) < 9223372036854775809”,
 Cases >> REWRITE_TAC [vmRootCapacityAt021_def,ONCE_REWRITE_RULE [ADD_COMM] ADD1,GSYM LSL_ADD,EVAL “(0x8000000000000000w:word64) << 1”] >>
 simp []);
val resource_overflow = solve "vm_root_resource_overflow_boundary"
 (gen_tac >> strip_tac >> fs [vmRootStopAfter021_def] >>
  mp_tac (Q.SPEC `n - 1` resource_high) >> simp []);
val resource_wrap = solve "vm_root_resource_final_double_wrap_boundary"
 (simp [vmRootStopAfter021_def,vmRootCapacityAt021_def,vmRootSafeInput021_def] >>
  conj_tac >- (rpt strip_tac >> `j = 0` by decide_tac >> simp []) >> qexists_tac `2` >> EVAL_TAC);
val resource_exp_bound = prove(
 “!(scale:num) (j:num). 0 < scale /\ scale * (2:num) ** j < (2:num) ** 64 ==> j < 64”,
 rpt strip_tac >>
 `(2:num) ** j <= scale * (2:num) ** j` by
    (Cases_on `scale` >> fs [MULT_CLAUSES]) >>
 metis_tac [LESS_EQ_LESS_TRANS, MATCH_MP EXP_BASE_LT_MONO (DECIDE “(1:num) < 2”)]);
val resource_bound = solve "vm_root_resource_iteration_bound"
 (rpt gen_tac >> strip_tac >>
  `0 < w2n cap` by metis_tac [w2n_eq_0,NOT_ZERO_LT_ZERO] >>
  `w2n cap * (2:num) ** n < (2:num) ** 64` by
    (first_x_assum (qspec_then `n` mp_tac) >>
     mp_tac (Q.SPEC `vmRootCapacityAt021 cap n` (INST_TYPE [alpha |-> “:64”] w2n_lt)) >>
     simp [dimword_def] >> decide_tac) >>
  `n < 64` by metis_tac [resource_exp_bound] >>
  fs [vmRootStopAfter021_def] >> decide_tac);
val resource_shift = prove(
 “!cap:word64. !j:num.
   0 < w2n cap /\ w2n cap * 2 ** j < 2 ** 64 ==>
   w2n (vmRootCapacityAt021 cap j) = w2n cap * 2 ** j”,
 rpt gen_tac >> strip_tac >>
 `j < 64` by metis_tac [resource_exp_bound] >>
 mp_tac (Q.SPECL [`j`,`w2n (cap:word64)`] (INST_TYPE [alpha |-> “:64”] word_lsl_n2w)) >>
 REWRITE_TAC [vmRootCapacityAt021_def,n2w_w2n] >> disch_then SUBST1_TAC >>
 `~(dimindex (:64) - 1 < j)` by simp [] >> ASM_REWRITE_TAC [] >> ASM_SIMP_TAC std_ss [w2n_n2w,dimword_def,LESS_MOD,dimindex_64] >> fs []);
val resource_finite = solve "vm_root_resource_finite_safe"
 (rpt gen_tac >> simp_tac bool_ss [vmRootSafeInput021_def] >> strip_tac >>
  `0 < w2n cap` by metis_tac [w2n_eq_0,NOT_ZERO_LT_ZERO] >>
  `!j. j <= k + 1 ==> w2n (vmRootCapacityAt021 cap j) = w2n cap * 2 ** j`
    by metis_tac [resource_shift] >>
  mp_tac (Q.SPEC `λi:num. w2n (target:word64) <= w2n (cap:word64) * 2 ** i` WOP) >>
  BETA_TAC >> impl_tac >- (qexists_tac `k` >> simp []) >> strip_tac >>
  `n <= k` by metis_tac [NOT_LESS] >>
  qexists_tac `n + 1` >>
  simp_tac bool_ss [vmRootStopAfter021_def] >>
  rpt conj_tac >> TRY decide_tac
  >- (rpt strip_tac >> `j < n /\ j <= k + 1` by decide_tac >>
      metis_tac [NOT_LESS_EQUAL])
  >- (`n <= k + 1` by decide_tac >> simp [])
  >> rpt strip_tac >> `j <= k + 1` by decide_tac >> metis_tac []);
