open buriL3VmRootResources021Theory;
val caller_size_exact = solve "vm_root_caller_allocation_size_exact"
 (rpt gen_tac >> EVAL_TAC >> Omega.OMEGA_TAC);
val caller_size_boundary = solve "vm_root_caller_allocation_size_boundary"
 (EVAL_TAC);
val caller_zero_fallback = solve "vm_root_caller_zero_fallback_loop"
 (rpt gen_tac >> strip_tac >> fs [vmRootStopAfter021_def,vmRootCapacityAt021_def] >> EVAL_TAC >> decide_tac);
val caller_full_eq = solve "vm_root_caller_full_implies_equality"
 (rpt gen_tac >> strip_tac >>
  Omega.OMEGA_TAC);
val caller_no_wrap = solve "vm_root_caller_size_bound_gives_increment_no_wrap"
 (rpt gen_tac >> strip_tac >>
  fs [caller_size_exact] >> Omega.OMEGA_TAC);
val caller_both_fail = solve "vm_root_caller_size_and_loop_both_fail_boundary"
 (EVAL_TAC);
val caller_size_implies_loop = solve "vm_root_caller_size_safe_implies_loop_no_wrap"
 (rpt gen_tac >> strip_tac >> decide_tac);
val caller_nonvacuity = solve "vm_root_caller_input_bound_nonvacuity"
 (qexists_tac `0` >> qexists_tac `1` >> EVAL_TAC);
(* Copied from the arithmetic shift lemmas used by the resource proofs. *)
val caller_exp_bound = prove(
 “!(scale:num) (j:num). 0 < scale /\ scale * (2:num) ** j < (2:num) ** 64 ==> j < 64”,
 rpt strip_tac >>
 `(2:num) ** j <= scale * (2:num) ** j` by
    (Cases_on `scale` >> fs [MULT_CLAUSES]) >>
 metis_tac [LESS_EQ_LESS_TRANS, MATCH_MP EXP_BASE_LT_MONO (DECIDE “(1:num) < 2”)]);
val caller_shift = prove(
 “!cap:word64. !j:num.
   0 < w2n cap /\ w2n cap * 2 ** j < 2 ** 64 ==>
   w2n (vmRootCapacityAt021 cap j) = w2n cap * 2 ** j”,
 rpt gen_tac >> strip_tac >>
 `j < 64` by metis_tac [caller_exp_bound] >>
 mp_tac (Q.SPECL [`j`,`w2n (cap:word64)`] (INST_TYPE [alpha |-> “:64”] word_lsl_n2w)) >>
 REWRITE_TAC [vmRootCapacityAt021_def,n2w_w2n] >> disch_then SUBST1_TAC >>
 `~(dimindex (:64) - 1 < j)` by simp [] >> ASM_REWRITE_TAC [] >> ASM_SIMP_TAC std_ss [w2n_n2w,dimword_def,LESS_MOD,dimindex_64] >> fs []);
val caller_positive_full = solve "vm_root_caller_positive_full_loop"
 (rpt gen_tac >> strip_tac >>
  `w2n (vmRootCapacityAt021 cap 1) = w2n cap * 2` by
    (mp_tac (Q.SPECL [`cap`,`1`] caller_shift) >>
     impl_tac >- (fs [EXP] >> Omega.OMEGA_TAC) >> simp [EXP]) >>
  `w2n (vmRootCapacityAt021 cap 2) = w2n cap * 4` by
    (mp_tac (Q.SPECL [`cap`,`2`] caller_shift) >>
     impl_tac >- (fs [EXP] >> Omega.OMEGA_TAC) >> simp [EXP]) >>
  `w2n (n2w (w2n cap + 1):word64) = w2n cap + 1` by
    (rw [w2n_n2w] >> EVAL_TAC >> fs [LESS_MOD]) >>
  `!j:num. j + 1 < 2 ==> w2n (vmRootCapacityAt021 cap j) < w2n cap + 1` by
    (rpt strip_tac >> `j = 0` by decide_tac >> fs [vmRootCapacityAt021_def]) >>
  `w2n (n2w (w2n cap + 1):word64) <= w2n (vmRootCapacityAt021 cap 1)` by
    (fs [] >> decide_tac) >>
  simp [vmRootStopAfter021_def]);

val caller_positive_full_boundary = solve "vm_root_caller_positive_full_loop_boundary"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`cap`,`2`] caller_shift) >>
  impl_tac >- (fs [EXP] >> metis_tac [MULT_COMM]) >>
  simp [EXP] >> metis_tac [MULT_COMM]);
