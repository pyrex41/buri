val save_gap = prove(
 “stackLayout021 (λa:word64. 64 <= w2n a) 256w 0w 64w”,
 simp [stackLayout021_def] >> gen_tac >> strip_tac >>
 CCONTR_TAC >> fs [NOT_LESS_EQUAL] >>
 `p = n2w (w2n (p + 0xFFFFFFFFFFFFFFD0w)) + 48w` by simp [] >>
 qabbrev_tac `i = w2n (p + 0xFFFFFFFFFFFFFFD0w)` >>
 `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/
  i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15`
   by decide_tac >>
 qpat_x_assum `stackLive021 _ _ _ _` mp_tac >>
 gvs [] >> EVAL_TAC);
