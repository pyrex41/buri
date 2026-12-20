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
