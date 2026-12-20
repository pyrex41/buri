val bridge_layout = prove(
 “helperLayout021 (λp. 65536 <= w2n p) 0w 256w 4096w”,
 rewrite_tac [helperLayout021_def] >> conj_tac
 >- (simp [stackLayout021_def] >> gen_tac >> strip_tac >>
     CCONTR_TAC >> fs [NOT_LESS_EQUAL] >>
     `p = n2w (w2n (p + 0xFFFFFFFFFFFFF010w)) + 4080w` by simp [] >>
     `w2n (p + 0xFFFFFFFFFFFFF010w) < 16` by fs [] >>
     qpat_x_assum `stackLive021 _ _ _ _` mp_tac >>
     qabbrev_tac `i = w2n (p + 0xFFFFFFFFFFFFF010w)` >>
     `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/
      i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15`
       by decide_tac >> gvs [] >> EVAL_TAC) >>
 conj_tac >- EVAL_TAC >>
 gen_tac >> strip_tac >> simp [EVERY_DEF] >>
 rpt conj_tac >> CCONTR_TAC >> fs [NOT_LESS_EQUAL] >>
 qpat_x_assum `helperLive021 _ _ _` mp_tac >>
 first_assum (fn th => let
      val d = rand (rand (rand (rator (concl th))))
      val t = rand (rator (concl th))
   in `p = n2w ^t - ^d` by simp [] >>
      qabbrev_tac `i = ^t`
   end) >>
 `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7`
   by decide_tac >>
 gvs [] >> EVAL_TAC);
