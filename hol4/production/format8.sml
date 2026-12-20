val _ = numLib.prefer_num();
val digits_inj = prove(
 “!k x y. fmt8_digits k x = fmt8_digits k y ==> x = y”,
 Induct >> simp[fmt8_digits_def] >>
 rpt gen_tac >> Cases_on ‘x < 128’ >> Cases_on ‘y < 128’ >>
 simp[] >> strip_tac >>
 ‘x DIV 128 = y DIV 128’ by metis_tac[] >>
 metis_tac[DIVISION,DECIDE “0 < 128”]);

val rot_unique = prove(
 “!a b c d. b < 2 /\ d < 2 /\ 2 * a + b = 2 * c + d ==> a = c /\ b = d”,
 Omega.OMEGA_TAC);
val rot_inj = prove(
 “!x y. x < 2 ** 32 /\ y < 2 ** 32 ==>
    (2 * (x MOD 2147483648) + x DIV 2147483648 =
     2 * (y MOD 2147483648) + y DIV 2147483648 ==> x = y)”,
 rpt gen_tac >> strip_tac >>
 ‘x DIV 2147483648 < 2 /\ y DIV 2147483648 < 2’ by fs[DIV_LT_X] >>
 strip_tac >>
 ‘x MOD 2147483648 = y MOD 2147483648 /\ x DIV 2147483648 = y DIV 2147483648’
    by metis_tac[rot_unique] >>
 metis_tac[DIVISION,DECIDE “0 < 2147483648”]);

val _ = solve "format8_injective"
 (rewrite_tac[fmt8_word_def] >> metis_tac[digits_inj,rot_inj]);

val digits_bound = prove(
 “!x. x < 4294967296 ==>
    0 < LENGTH (fmt8_digits 4 x) /\ LENGTH (fmt8_digits 4 x) <= 5 /\
    EVERY (λb. b < 256) (fmt8_digits 4 x)”,
 gen_tac >> strip_tac >>
 REWRITE_TAC [DECIDE “4 = SUC (SUC (SUC (SUC 0)))”,fmt8_digits_def] >>
 rpt COND_CASES_TAC >> fs[DIV_LT_X,MOD_LESS,DECIDE “!n. n + 128 < 256 <=> n < 128”] >>
 rpt (pop_assum mp_tac) >> Omega.OMEGA_TAC);

val rot_bound = prove(
 “!a b. a < 2147483648 /\ b < 2 ==> 2 * a + b < 4294967296”,
 Omega.OMEGA_TAC);

val _ = solve "format8_bytes" (
 rewrite_tac[fmt8_word_def] >> rpt gen_tac >> strip_tac >>
 irule digits_bound >> irule rot_bound >> fs[DIV_LT_X,MOD_LESS]);
