val shift_bits = prove(
 “!x:word64. x && 3w = 0w ==>
   let h = word_asr x 2 in
   (h+h)+(h+h) = x /\ word_msb h = word_msb (h+h) /\
   word_msb (h+h) = word_msb ((h+h)+(h+h))”,
 simp [LET_THM] >> blastLib.BBLAST_TAC);

val double_ok = prove(
 “!h:word64. word_msb h = word_msb (h+h) ==>
      signed021 (h+h) = signed021 h + signed021 h”,
 gen_tac >> mp_tac (Q.ISPECL [`h:word64`,`h:word64`] overflow) >>
 rewrite_tac [arSigned] >> metis_tac []);

val scale_four = prove(
 “!i j:int. 4 * i = j ==> i = j / 4”,
 rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> simp [INT_DIV_LMUL]);

val scale_shift = prove(
 “!h x:word64. (h+h)+(h+h) = x /\ word_msb h = word_msb (h+h) /\
    word_msb (h+h) = word_msb ((h+h)+(h+h)) ==> 4 * signed021 h = signed021 x”,
 rpt gen_tac >> strip_tac >> imp_res_tac double_ok >>
 qpat_x_assum `_ = x` (SUBST1_TAC o SYM) >> intLib.ARITH_TAC);

val run_shift = solve "run_shift"
 (gen_tac >> disch_tac >>
  drule (SIMP_RULE bool_ss [LET_THM] shift_bits) >>
  disch_then (fn th => let val eq = MATCH_MP scale_shift th
                        in ACCEPT_TAC (CONJ (MATCH_MP scale_four eq) eq) end));

val signed_bounds = prove(
 “!x:word64. -9223372036854775808 <= signed021 x /\ signed021 x < 9223372036854775808”,
 gen_tac >> mp_tac (Q.ISPEC `x:word64` w2i_ge) >> mp_tac (Q.ISPEC `x:word64` w2i_le) >>
 simp [arSigned] >> intLib.ARITH_TAC);

val run_exact = solve "run_exact"
 (Cases >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `x` signed_bounds) >> mp_tac (Q.SPEC `y` signed_bounds) >>
  drule_all run_shift >> imp_res_tac run_shift >>
  SIMP_TAC bool_ss [LET_THM,runValue021_def,COND_CLAUSES,
     GSYM (CONJUNCT1 (SPEC_ALL fnAddOk)),GSYM (CONJUNCT1 (SPEC_ALL fnSubOk))] >>
  rewrite_tac [fit021_def,value021_def] >> rpt strip_tac >>
  TRY (irule scale_four) >> intLib.ARITH_TAC);

val run_fit_bits = prove(
 “!r:word64. runFits021 r <=> 0xe000000000000000w <= r /\ r < 0x2000000000000000w”,
 rewrite_tac [runFits021_def] >> blastLib.BBLAST_TAC);

val run_fit_signed = prove(
 “!r:word64. runFits021 r <=> -2305843009213693952 <= signed021 r /\ signed021 r < 2305843009213693952”,
 rewrite_tac [run_fit_bits,WORD_LEi,WORD_LTi,arSigned] >>
 simp [EVAL “w2i (0xe000000000000000w:word64)”,EVAL “w2i (0x2000000000000000w:word64)”]);

val run_fit = solve "run_fit"
 (rpt gen_tac >> disch_then (mp_tac o MATCH_MP (Q.SPEC `sub` run_exact)) >>
  SIMP_TAC bool_ss [run_fit_signed,fit021_def,LET_THM] >> intLib.ARITH_TAC);

val run_value_witness = solve "run_value_witness"
 (rpt gen_tac >>
  map_every qexists_tac [`if fits then 0w else 0x7ffffffffffffffcw`,
                         `if sub then 0xfffffffffffffffcw else 4w`] >>
  Cases_on `sub` >> Cases_on `fits` >> EVAL_TAC);
