val bytes_keep = prove(
 “!m m' ex bytes.
   EVERY (λ(p,b). m p = SOME b /\ ex p) bytes /\
   (!p. ex p ==> m' p = m p) ==>
   EVERY (λ(p,b). m' p = SOME b /\ ex p) bytes”,
 simp [EVERY_MEM] >> rpt gen_tac >> strip_tac >>
 Cases >> simp [] >> strip_tac >>
 qpat_x_assum `!x. MEM x _ ==> _` (qspec_then `(q,r)` mp_tac) >> simp [] >> strip_tac >> simp []);

val keep8 = prove(
 “!m m' a. (!i:num. i < 8 ==> m' (a + n2w i) = m (a + n2w i)) ==>
    readLE021 8 m' a = readLE021 8 m a”,
 rpt gen_tac >> strip_tac >>
 first_x_assum (fn h => MAP_EVERY (assume_tac o SIMP_RULE (srw_ss()) [] o C SPEC h)
    [“0”,“1”,“2”,“3”,“4”,“5”,“6”,“7”]) >>
 PURE_REWRITE_TAC (readLE021_def :: map numLib.num_CONV [“8”,“7”,“6”,“5”,“4”,“3”,“2”,“1”]) >>
 simp [GSYM WORD_ADD_ASSOC]);
