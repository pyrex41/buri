open buriRVEntryStepTheory buriRVDispatchTheory;
val _ = solve "arity_exit"
 (Cases >> rpt strip_tac >> EVAL_TAC >> fs []);


val idxBound = prove(
 ``!ins len inst. rv_decode ins = SOME (len,inst) ==>
    (case inst of
       RVLoad d s off => s < 32
     | RVAddI d s imm => s < 32
     | RVAndI d s imm => s < 32
     | RVBranch eq s idx2 off => s < 32 /\ idx2 < 32
     | RVShiftR d sh => d < 32
     | RVShiftI d s sh => s < 32
     | RVAdd d s idx2 => s < 32 /\ idx2 < 32
     | RVSub d s idx2 => s < 32 /\ idx2 < 32
     | RVOr d s idx2 => s < 32 /\ idx2 < 32
     | RVXor d s idx2 => s < 32 /\ idx2 < 32
     | RVSltu d s idx2 => s < 32 /\ idx2 < 32
     | RVJumpR s => s < 32)``,
  `(!ins lo. rv_field ins lo 5 < 32) /\ (!ins lo. 8 + rv_field ins lo 3 < 32)` by
    (conj_tac >> rpt gen_tac >- simp [rv_field_def,MOD_LESS] >> irule (DECIDE ``!n:num. n < 8 ==> 8+n < 32``) >> simp [rv_field_def,MOD_LESS]) >>
  rpt gen_tac >> simp_tac bool_ss [rv_decode_def,LET_THM] >>
  rpt (match_mp_tac (prove(``!b x y z P. ((x = z ==> P) /\ (y = z ==> P)) ==> (((if b then x else y) = z) ==> P)``, Cases >> simp [])) >> conj_tac) >>
  rpt strip_tac >> gvs [] >> TRY (IF_CASES_TAC >> simp []));

val stepAgree = prove(
 ``!mem ins pc ra rb. (!i:num. i < 32 ==> ra i = rb i) ==>
    agrees021 (rv_step mem ins pc ra) (rv_step mem ins pc rb)``,
 rpt gen_tac >> strip_tac >> Cases_on `word_bit 0 pc` >- simp [rv_step_def,LET_THM,agrees021_def] >>
 Cases_on `rv_decode ins` >- simp [rv_step_def,LET_THM,agrees021_def] >>
 PairCases_on `x` >> drule idxBound >> Cases_on `x1` >>
 simp [] >> rpt strip_tac >> simp [rv_step_def,LET_THM,agrees021_def] >>
 TRY (IF_CASES_TAC >> fs [] >> Cases_on `mem (c + if n0 = 0 then 0w else rb n0)` >> simp []) >> rpt strip_tac >> simp []);


val bankSS = bool_ss ++ optionSimps.OPTION_ss ++ pairSimps.PAIR_ss;
val runAgree = prove(
 ``!n mem pc ra rb. (!i:num. i < 32 ==> ra i = rb i) ==>
    agrees021 (follow_bank021 n mem pc (GENLIST ra 32)) (direct021 n mem pc rb)``,
 Induct >> rpt gen_tac >> strip_tac
 >- (asm_simp_tac bankSS [pairTheory.pair_case_thm,follow_bank021_def,direct021_def,agrees021_def,from_bank021_def,listTheory.EL_GENLIST] >>
     rpt strip_tac >> asm_simp_tac bankSS [pairTheory.pair_case_thm,listTheory.EL_GENLIST]) >>
 Cases_on `fetch_trace pc` >- (asm_simp_tac bankSS [pairTheory.pair_case_thm,follow_bank021_def,direct021_def,agrees021_def]) >>
 `agrees021 (rv_step mem x pc (from_bank021 (GENLIST ra 32))) (rv_step mem x pc rb)` by
   (irule stepAgree >> rpt strip_tac >> asm_simp_tac bankSS [pairTheory.pair_case_thm,from_bank021_def,listTheory.EL_GENLIST]) >>
 Cases_on `rv_step mem x pc (from_bank021 (GENLIST ra 32))` >>
 Cases_on `rv_step mem x pc rb` >> full_simp_tac bankSS [pairTheory.pair_case_thm,follow_bank021_def,direct021_def,agrees021_def] >>
 PairCases_on `x'` >> PairCases_on `x''` >> gvs [] >> metis_tac [agrees021_def]);

val _ = solve "register_materialization"
 (rpt gen_tac >> PURE_REWRITE_TAC [follow021_def] >> irule runAgree >> simp []);
