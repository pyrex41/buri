val bridge_layout = prove(
 “helperLayout021 (λp. (65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368))) 0w 256w 4096w”,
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
val live_ex_eq = prove(
 “(λp:word64. (65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368)) \/ w2n (p - 0x5d5a0w) < 596) =
   (λp:word64. (65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368)))”,
 simp [FUN_EQ_THM] >> gen_tac >> Cases_on `(65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368))` >> simp [] >>
 simp [word_add_def,w2n_n2w,dimword_64] >> decide_tac);

val live_helper_layout = prove(
 “helperLayout021 (λp:word64. (65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368)) \/ w2n (p - 0x5d5a0w) < 596)
     0w 256w 4096w”,
 rewrite_tac [live_ex_eq] >> ACCEPT_TAC bridge_layout);

val live_run_layout = prove(
 “runStackLayout021 (λp:word64. (65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368))) 256w 0w 4080w”,
 simp [runStackLayout021_def] >> gen_tac >> strip_tac >>
 CCONTR_TAC >> fs [NOT_LESS_EQUAL] >>
 `p = n2w (w2n (p + 0xFFFFFFFFFFFFF0C0w)) + 3904w` by simp [] >>
 qabbrev_tac `i = w2n (p + 0xFFFFFFFFFFFFF0C0w)` >>
 qpat_x_assum `runStackLive021 _ _ _ _ _` mp_tac >>
 qpat_x_assum `p = _` SUBST1_TAC >>
 simp [runStackLive021_def,stackLive021_def] >>
 simp [word_add_def,w2n_n2w,dimword_64] >>
 `i MOD 18446744073709551616 = i` by (irule LESS_MOD >> decide_tac) >>
 asm_rewrite_tac [] >>
 decide_tac);
