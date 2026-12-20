val store_agree = prove(
 “!m mem a v. (!p b. m p = SOME b ==> mem p = b) ==>
   !p b. storeLE021 SOME m a v p = SOME b ==> storeLE021 I mem a v p = b”,
 rpt gen_tac >> strip_tac >> rpt gen_tac >>
 simp [storeLE021_def,combinTheory.UPDATE_def] >>
 rpt (IF_CASES_TAC >> simp []) >> metis_tac []);

val store_align = prove(
 “!a:word64. a && 7w = 0w ==>
   (a + 16w) && 7w = 0w /\ (a + 24w) && 7w = 0w /\
   (a + 56w) && 7w = 0w /\ (a + 64w) && 7w = 0w”,
 blastLib.BBLAST_TAC);
