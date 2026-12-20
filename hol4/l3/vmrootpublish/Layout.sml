val live_add = prove(
 “!a:word64. !i:num. w2n a + i < 2 ** 64 ==>
     w2n (a + n2w i) = w2n a + i”,
 rpt strip_tac >> `i < 2 ** 64` by decide_tac >>
 ASM_SIMP_TAC bool_ss [word_add_def,w2n_n2w,EVAL “dimword (:64)”,EVAL “2 ** 64”,LESS_MOD] >>
 fs [LESS_MOD]);
val live_shift = prove(
 “!a:word64. a << 3 = n2w (8 * w2n a)”,
 gen_tac >> CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM n2w_w2n))))) >>
 simp_tac bool_ss [word_lsl_n2w,EVAL “dimindex (:64) - 1 < 3”,EVAL “2 ** 3”,MULT_COMM] >> simp []);
val live_offsets = prove(
 “!m r cap. vmRootLiveLayout021 m r cap ==>
   w2n (r 8 + 312w) = w2n (r 8) + 312 /\
   w2n (r 8 + 320w) = w2n (r 8) + 320 /\
   w2n (r 8 + 328w) = w2n (r 8) + 328 /\
   w2n (r 10 + (r 13 << 3)) = w2n (r 10) + 8 * w2n (r 13) /\
   (!i. i < w2n cap ==> w2n (r 10 + n2w (8*i)) = w2n (r 10) + 8*i)”,
 rewrite_tac [vmRootLiveLayout021_def,live_shift] >>
 rpt strip_tac >> irule live_add >> decide_tac);

val live_byte = prove(
 “!p a:word64. !put m x.
    w2n a + 8 < 2 ** 64 /\ (w2n p < w2n a \/ w2n a + 8 <= w2n p) ==>
    storeLE021 put m a x p = m p”,
 rpt gen_tac >> strip_tac >>
 `!i. i < 8 ==> p <> a + n2w i` by
   (rpt strip_tac >> `w2n (a + n2w i) = w2n a + i` by (irule live_add >> decide_tac) >>
    gvs [] >> decide_tac) >>
 qpat_x_assum `!i. i < 8 ==> _` (fn th =>
    simp ([storeLE021_def,combinTheory.UPDATE_def] @
      map (fn i => SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) th)) [0,1,2,3,4,5,6,7])));

val live_read_skip = prove(
 “!a b:word64. !m x.
    w2n b + 8 < 2 ** 64 /\ w2n a + 8 < 2 ** 64 /\
    (w2n a + 8 <= w2n b \/ w2n b + 8 <= w2n a) ==>
    readLE021 8 (storeLE021 SOME m b x) a = readLE021 8 m a”,
 rpt gen_tac >> strip_tac >>
 `!i. i < 8 ==> storeLE021 SOME m b x (a + n2w i) = m (a + n2w i)` by
    (rpt strip_tac >> irule live_byte >>
     `w2n (a + n2w i) = w2n a + i` by (irule live_add >> decide_tac) >> decide_tac) >>
 qpat_x_assum `!i. i < 8 ==> _` (fn th =>
    simp (EVAL “readLE021 8 m a” ::
      map (fn i => SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) th)) [0,1,2,3,4,5,6,7])));
