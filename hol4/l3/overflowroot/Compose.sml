val projected_components = prove(
 “!protect m ex. raiseInstall021 raiseWithProjection021 m ex /\
    (!p:word64. raiseProjectionExec021 p ==> protect p) ==>
    raiseFrameCode021 (protectedInputMap021 protect m) ex /\
    raiseQuietCode021 (protectedInputMap021 protect m) ex /\
    raiseRootCode021 (protectedInputMap021 protect m) ex”,
 rpt gen_tac >> strip_tac >>
 drule checked_locked_install_implies_components >> strip_tac >>
 fs [raiseFrameCode021_def,raiseQuietCode021_def,raiseRootCode021_def,
     protectedInputMap021_def,raiseProjectionExec021_def,raiseProjectionBase021_def,
     raiseFrameBytes021_def,raiseQuietBytes021_def,raiseRootBytes021_def,
     raiseInstall021_def] >> metis_tac []);

val keep8 = prove(
 “!m m' a. (!i:num. i < 8 ==> m' (a + n2w i) = m (a + n2w i)) ==>
    readLE021 8 m' a = readLE021 8 m a”,
 rpt gen_tac >> strip_tac >>
 first_x_assum (fn h => MAP_EVERY (assume_tac o SIMP_RULE (srw_ss()) [] o C SPEC h)
    [“0”,“1”,“2”,“3”,“4”,“5”,“6”,“7”]) >>
 PURE_REWRITE_TAC (readLE021_def :: map numLib.num_CONV [“8”,“7”,“6”,“5”,“4”,“3”,“2”,“1”]) >>
 simp [GSYM WORD_ADD_ASSOC]);
val protected_count_read = prove(
 “!protect m vm.
    countBytesProtected021 protect vm /\ readLE021 8 m (vm+104w) = SOME 0w ==>
    readLE021 8 (protectedInputMap021 protect m) (vm+104w) = SOME 0w”,
 rpt gen_tac >> strip_tac >>
 `readLE021 8 (protectedInputMap021 protect m) (vm+104w) = readLE021 8 m (vm+104w)`
  by (irule keep8 >> fs [countBytesProtected021_def,protectedInputMap021_def]) >>
 asm_rewrite_tac []);

val actual_read = prove(
 “!n m st v a. (!p b. m p = SOME b ==> st.MEM8 p = b) /\
    readLE021 n m a = SOME v ==>
    readLE021 n (λp. SOME (st.MEM8 p)) a = SOME v”,
 Induct >> simp [readLE021_def] >> rpt gen_tac >>
 Cases_on `m a` >> simp [] >>
 Cases_on `readLE021 n m (a + 1w)` >> simp [] >>
 strip_tac >> first_x_assum (qspecl_then [`m`,`st`,`x'`,`a+1w`] mp_tac) >>
 simp [] >> strip_tac >> `st.MEM8 a = x` by (first_assum irule >> simp []) >> simp []);

val overflow_root_entry = solve "overflow_root_entry"
 (PURE_REWRITE_TAC [LET_THM,overflowRootProtect021_def] >> BETA_TAC >>
  rpt gen_tac >> strip_tac >>
  drule_all projected_components >> strip_tac >>
  drule_all protected_count_read >> strip_tac >>
  drule_all checked_raise_protected_callee >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all checked_overflow_raise >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  mp_tac (Q.SPECL [`protectedInputMap021 protect m`,`ex`,
    `λi. GPR (n2w i) (FUNPOW Next (if sub then 97 else 98) st)`,
    `FUNPOW Next (if sub then 97 else 98) st`] checked_raise_empty_call) >>
  impl_tac >- fs [] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
  `FUNPOW Next (if sub then 112 else 113) st =
   FUNPOW Next 15 (FUNPOW Next (if sub then 97 else 98) st)`
   by (Cases_on `sub` >> simp [GSYM FUNPOW_ADD]) >>
  `FUNPOW Next (if sub then 107 else 108) st =
   FUNPOW Next 10 (FUNPOW Next (if sub then 97 else 98) st)`
   by (Cases_on `sub` >> simp [GSYM FUNPOW_ADD]) >>
  qpat_x_assum `bareStateL3021 _ _ _ (FUNPOW Next 15 _)`
   (strip_assume_tac o PURE_REWRITE_RULE [buriL3Arity021Theory.bareStateL3021_def]) >>
  drule_all actual_read >> strip_tac >>
  fs [raiseEmptyPostRegs021_def,raiseFrameBase021_def,combinTheory.UPDATE_def,
      buriL3Arity021Theory.hostFrameL3021_def] >>
  gvs []);
