val pub_read_same = prove(
 “!m a x. readLE021 8 (storeLE021 SOME m a x) a = SOME x”,
 simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);
val pub_shift_back = prove(“!a:word64. a && 7w = 0w ==> (a >>> 3) << 3 = a”, blastLib.BBLAST_TAC);
val pub_mask = prove(
 “!a:word64. a && 7w = 0w ==>
    a && ~~~7w = a /\ (a+1w) && ~~~7w = a /\ (a+2w) && ~~~7w = a /\
    (a+3w) && ~~~7w = a /\ (a+4w) && ~~~7w = a /\ (a+5w) && ~~~7w = a /\
    (a+6w) && ~~~7w = a /\ (a+7w) && ~~~7w = a”,
 gen_tac >> strip_tac >> drule pub_shift_back >>
 disch_then (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >> rpt conj_tac >> blastLib.BBLAST_TAC);
val pub_away = prove(
 “!b p m v. b && 7w = 0w /\ p && ~~~7w <> b ==> storeLE021 SOME m b v p = m p”,
 rpt gen_tac >> strip_tac >> drule pub_mask >> strip_tac >>
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);
val pub_read_skip = prove(
 “!m a b x. a && 7w = 0w /\ b && 7w = 0w /\ a <> b ==>
   readLE021 8 (storeLE021 SOME m b x) a = readLE021 8 m a”,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPEC `a` pub_mask) >> simp [] >> strip_tac >>
 simp [EVAL “readLE021 8 m a”,pub_away]);
