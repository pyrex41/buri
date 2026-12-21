(* Thread the complete bare state through the entry, saves and comparison.
   Discharge each checked theorem's premises before exposing its results. *)
local
  val advance =
    impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                 fs [combinTheory.UPDATE_APPLY]) >>
    PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
    DISCH_THEN (map_every assume_tac o CONJUNCTS)

  val forward =
    rpt gen_tac >> PURE_REWRITE_TAC [allocatorSizeComparedCode021_def] >>
    DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
    mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`]
      checked_allocator_realloc_two_step_forwarding) >> advance

  fun finish steps regs saved =
    PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
    rewrite_tac [GSYM (EVAL steps), FUNPOW_ADD, numLib.num_CONV “1”,
                 FUNPOW_SUC, CONJUNCT1 FUNPOW] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    TRY (fs [regs,allocatorSizeLimitWord021_def,allocatorSizeLimit021_def,
             WORD_LO,combinTheory.UPDATE_APPLY] >> NO_TAC) >>
    fs [bareStateL3021_def,hostFrameL3021_def,regs,saved,
        allocatorSizeLimitWord021_def,allocatorSizeLimit021_def,
        WORD_LO,combinTheory.UPDATE_APPLY]
in
  val checked_allocator_size_nonnull_same_state_comparison = solve "allocator_size_nonnull_same_state_comparison"
   (forward >>
    mp_tac (Q.SPECL [`m`,`ex`,`(6 =+ 0x4e1eew) r`,`FUNPOW Next 2 st`]
      checked_allocator_nonnull_prefix_to_size_guard) >>
    advance >>
    mp_tac (Q.SPECL [`allocatorGuardSavedMem021 m ((6 =+ 0x4e1eew) r)`,
      `ex`,`allocatorGuardRegs021 ((6 =+ 0x4e1eew) r)`,
      `FUNPOW Next 14 (FUNPOW Next 2 st)`]
      checked_allocator_size_guard_two_way) >>
    advance >>
    finish “1 + (14 + 2)” allocatorGuardRegs021_def
      allocatorGuardSavedTotalMem021_def);

  val checked_allocator_size_null_same_state_comparison = solve "allocator_size_null_same_state_comparison"
   (forward >>
    mp_tac (Q.SPECL [`m`,`ex`,`(6 =+ 0x4e1eew) r`,`FUNPOW Next 2 st`]
      checked_allocator_null_delegation) >>
    advance >>
    `((6 =+ 0x4d22aw) ((10 =+ r 11) ((6 =+ 0x4e1eew) r))) =
       ((10 =+ r 11) ((6 =+ 0x4d22aw) r))` by
      (simp [FUN_EQ_THM,combinTheory.UPDATE_def] >> gen_tac >> rpt IF_CASES_TAC >> fs []) >>
    fs [GSYM FUNPOW_ADD,combinTheory.UPDATE_APPLY] >>
    mp_tac (Q.SPECL [`m`,`ex`,`(10 =+ r 11) ((6 =+ 0x4d22aw) r)`,`FUNPOW Next 6 st`]
      checked_allocator_malloc_prefix_to_size_compare) >>
    advance >>
    mp_tac (Q.SPECL [`allocatorMallocSavedMem021 m ((10 =+ r 11) ((6 =+ 0x4d22aw) r))`,
      `ex`,`allocatorMallocPrefixRegs021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r))`,
      `FUNPOW Next 11 (FUNPOW Next 6 st)`] checked_allocator_malloc_size_comparison_step) >>
    advance >>
    finish “1 + (11 + 6)” allocatorMallocPrefixRegs021_def
      allocatorMallocSavedTotalMem021_def);

end;
