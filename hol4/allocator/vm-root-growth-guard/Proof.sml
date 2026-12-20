val _ = solve "root_growth_zero_to_malloc"
 (rpt gen_tac >> strip_tac >>
  fs [rootGrowthLoaded021_def] >>
  mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`]
    checked_vm_root_growth_args_zero_fallback) >>
  impl_tac >- metis_tac [] >>
  simp [LET_THM] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,
    `(1 =+ 0x110fcw) ((11 =+ 512w) ((14 =+ 128w) ((9 =+ 64w) r)))`,
    `FUNPOW Next 8 st`] checked_allocator_realloc_two_step_forwarding) >>
  impl_tac >- metis_tac [] >>
  simp [LET_THM] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,
    `(6 =+ 0x4e1eew)
      ((1 =+ 0x110fcw) ((11 =+ 512w) ((14 =+ 128w) ((9 =+ 64w) r))))`,
    `FUNPOW Next 2 (FUNPOW Next 8 st)`] checked_allocator_null_delegation) >>
  impl_tac >- (rpt conj_tac >> simp [combinTheory.UPDATE_APPLY] >> metis_tac []) >>
  simp [LET_THM] >> strip_tac >>
  gvs [GSYM FUNPOW_ADD,bareStateL3021_def,hostFrameL3021_def,
       combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def,FUN_EQ_THM]);
val installed_code = prove(
 “vmRootResourcesCode021 (ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)) (K T) /\
   vmRootCode021 (ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)) (K T) /\
   allocatorReallocEntryCode021 (ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)) (K T) /\
   allocatorGuardCode021 (ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)) (K T)”,
 simp [vmRootResourcesCode021_def,vmRootResourcesBytes021_def,
       vmRootCode021_def,vmRootBytes021_def,
       allocatorReallocEntryCode021_def,allocatorReallocEntryBytes021_def,
       allocatorGuardCode021_def,allocatorGuardPrefixBytes021_def,
       allocatorNullDelegateBytes021_def] >> EVAL_TAC);

val state = prove(“!m r pc. ?st. bareStateL3021 m r pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with <| done := F; c_PC := K pc; c_NextFetch := K NONE;
     c_gpr := K (λx. r (w2n x));
     c_MCSR := K ((MCSR ARB) with
       <| mtohost := 0w;
          mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
          mstatus := (MCSR ARB).mstatus with VM := 0w;
          mie := (MCSR ARB).mie with
             <| STIE := F; SSIE := F; HTIE := F; HSIE := F; MTIE := F; MSIE := F |> |>);
     MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
 simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
       NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);

val modulo_bound_probe = prove(
 “!c:num. 0 < c /\ c < 1152921504606846976 ==>
   (0 < c MOD 18446744073709551616 /\
    c MOD 18446744073709551616 < 1152921504606846976) /\
   c < 18446744073709551616”,
 rpt strip_tac >>
 `c < 18446744073709551616` by Omega.OMEGA_TAC >>
 imp_res_tac arithmeticTheory.LESS_MOD >>
 ASM_REWRITE_TAC [] >> Omega.OMEGA_TAC);

val full_witness = solve "root_growth_full_witnesses"
 (rpt gen_tac >> strip_tac >>
  qexists_tac `ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >> qexists_tac `K T` >>
  qexists_tac `((12 =+ n2w (c + 1)) ((14 =+ n2w c)
    ((10 =+ 1w) ((2 =+ 0x4e300w) (K (0w:word64))))))` >>
  strip_assume_tac (Q.SPECL [`ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)`,
    `((12 =+ n2w (c + 1)) ((14 =+ n2w c)
      ((10 =+ 1w) ((2 =+ 0x4e300w) (K (0w:word64))))))`, `0x110e2w`] state) >>
  qexists_tac `st` >> strip_assume_tac installed_code >>
  simp [rootGrowthFull021_def,rootGrowthLoaded021_def,
        vmRootResourceInvariant021_def,combinTheory.UPDATE_APPLY,
        w2n_n2w,dimword_64,LESS_MOD] >>
  `c + 1 <= 2 ** 60` by Omega.OMEGA_TAC >>
  `2 ** 60 < 2 ** 64` by EVAL_TAC >>
  `c + 1 < 2 ** 64` by decide_tac >>
  `c < 2 ** 64` by decide_tac >>
  `w2n (n2w c:word64) = c` by
    (rw [w2n_n2w] >> EVAL_TAC >> fs [LESS_MOD]) >>
  simp [w2n_n2w,dimword_64,LESS_MOD] >>
  MATCH_MP_TAC modulo_bound_probe >>
  EVAL_TAC >> fs []);

val zero_witness = solve "root_growth_zero_witness"
 (qexists_tac `ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >> qexists_tac `K T` >>
  qexists_tac `((12 =+ 1w) ((14 =+ 0w) ((10 =+ 0w)
    ((2 =+ 0x4e300w) (K (0w:word64))))))` >>
  strip_assume_tac (Q.SPECL [`ALOOKUP (vmRootResourcesBytes021 ++ vmRootBytes021 ++ allocatorReallocEntryBytes021 ++ allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)`,
    `((12 =+ 1w) ((14 =+ 0w) ((10 =+ 0w)
      ((2 =+ 0x4e300w) (K (0w:word64))))))`, `0x110e2w`] state) >>
  qexists_tac `st` >> mp_tac installed_code >>
  simp [rootGrowthLoaded021_def,combinTheory.UPDATE_APPLY]);

(* The nonnull execution proof depends on the complete reviewed 14-step
   guard prefix. Keep the implication separate from the checked inventory
   until that theorem can be supplied by HOL4 modus ponens. *)
val growth_request = prove(
 “!floor c. vmRootResourceInvariant021 floor c c /\ 0 < c ==>
    let w = n2w (16*c):word64 in
    w2n w = 16*c /\
    ((w <+ 0x7fffffffffffefffw) <=> 16*c < 2 ** 63 - 4097) /\
    (w <+ 0x7fffffffffffefffw <=> vmRootRequestGuardArithmetic021 w) /\
    (w <+ 0x7fffffffffffefffw ==> vmRootResourceInvariant021 floor (c+1) (2*c))”,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`floor`,`c`,`c`] checked_vm_root_request_positive_capacity_exact) >>
 mp_tac (Q.SPECL [`floor`,`c`,`c`] checked_vm_root_request_positive_full_push_preserves_invariant) >>
 simp [vmRootAllocationRequest021_def,vmRootRequestGuardArithmetic021_def,WORD_LO] >>
 metis_tac []);
val allocator_nonnull_prefix_obligation =
 “!m ex r st.
   allocatorGuardCode021 m ex /\ r 10 <> 0w /\
   (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\
   bareStateL3021 m r 0x4e1f6w st ==>
   let post = FUNPOW Next 14 st in
   bareStateL3021 (allocatorGuardSavedMem021 m r)
     (allocatorGuardRegs021 r) 0x4e212w post /\
   allocatorGuardCode021 (allocatorGuardSavedMem021 m r) ex /\
   GPR 10w post = r 10 /\ GPR 11w post = r 11 /\
   GPR 12w post = 0x7fffffffffffefffw /\
   GPR 2w post = r 2 - 0x50w /\
   (!p. post.MEM8 p = allocatorGuardSavedTotalMem021 st r p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode”;

val root_growth_nonnull_goal =
 #2 (valOf (List.find (fn (name,_) => name = "root_growth_nonnull_guard") goals));
val root_growth_nonnull_conditional = prove(
 mk_imp(allocator_nonnull_prefix_obligation,root_growth_nonnull_goal),
 DISCH_THEN (fn prefix_imp =>
 rpt gen_tac >> PURE_REWRITE_TAC [rootGrowthFull021_def,rootGrowthLoaded021_def] >>
 DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 mp_tac (Q.SPECL [`m`,`ex`,`r`,`st`]
   checked_vm_root_growth_args_full_count_capacity) >>
 impl_tac >- fs [rootGrowthFull021_def,rootGrowthLoaded021_def,vmRootResourceInvariant021_def,WORD_SUB] >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 mp_tac (Q.SPECL [`m`,`ex`,
   `(1 =+ 0x110fcw) ((11 =+ n2w (16 * w2n (r 14)))
     ((14 =+ n2w (4 * w2n (r 14))) ((9 =+ n2w (2 * w2n (r 14))) r)))`,
   `FUNPOW Next 10 st`] checked_allocator_realloc_two_step_forwarding) >>
 impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs [combinTheory.UPDATE_APPLY]) >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 mp_tac (Q.SPECL [`m`,`ex`,
   `(6 =+ 0x4e1eew) ((1 =+ 0x110fcw)
     ((11 =+ n2w (16 * w2n (r 14)))
       ((14 =+ n2w (4 * w2n (r 14))) ((9 =+ n2w (2 * w2n (r 14))) r))))`,
   `FUNPOW Next 2 (FUNPOW Next 10 st)`] prefix_imp) >>
 impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs [combinTheory.UPDATE_APPLY]) >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 mp_tac (Q.SPECL [`allocatorGuardSavedMem021 m
     ((6 =+ 0x4e1eew) ((1 =+ 0x110fcw)
       ((11 =+ n2w (16 * w2n (r 14)))
         ((14 =+ n2w (4 * w2n (r 14))) ((9 =+ n2w (2 * w2n (r 14))) r)))))`,
   `ex`,
   `allocatorGuardRegs021 ((6 =+ 0x4e1eew) ((1 =+ 0x110fcw)
     ((11 =+ n2w (16 * w2n (r 14)))
       ((14 =+ n2w (4 * w2n (r 14))) ((9 =+ n2w (2 * w2n (r 14))) r)))))`,
   `FUNPOW Next 14 (FUNPOW Next 2 (FUNPOW Next 10 st))`]
   checked_allocator_size_guard_two_way) >>
 impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
 rewrite_tac [GSYM (EVAL “1 + (14 + (2 + 10))”),FUNPOW_ADD,
              numLib.num_CONV “1”,FUNPOW_SUC,CONJUNCT1 FUNPOW] >>
 mp_tac (Q.SPECL [`floor:num`,`w2n ((r:num->word64) 14)`] growth_request) >>
 impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 `(FUNPOW Next 10 st).MEM8 = st.MEM8` by (rw [FUN_EQ_THM] >> fs []) >>
 `(FUNPOW Next 2 (FUNPOW Next 10 st)).MEM8 = st.MEM8` by
   (rw [FUN_EQ_THM] >> fs []) >>
 rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
 TRY (fs [allocatorGuardRegs021_def,combinTheory.UPDATE_APPLY] >> NO_TAC) >>
 TRY (fs [bareStateL3021_def,hostFrameL3021_def,
          combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def,allocatorGuardSavedTotalMem021_def]) >>
 TRY (fs [allocatorGuardRegs021_def,combinTheory.UPDATE_APPLY,allocatorGuardSavedTotalMem021_def]) >>
 TRY (fs [FUN_EQ_THM]) >> TRY (IF_CASES_TAC >> fs [])));

val _ = let val th = root_growth_nonnull_conditional
            val tag = Thm.tag th
        in if null (hyp th) andalso (Tag.isEmpty tag orelse Tag.isDisk tag)
              andalso aconv (concl th)
                (mk_imp (allocator_nonnull_prefix_obligation,root_growth_nonnull_goal))
           then () else raise Fail "invalid conditional growth derivation"
        end;
