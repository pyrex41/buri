val live_ex_eq = prove(
 “(λp:word64. 65536 <= w2n p \/ w2n (p - 0x5d5a0w) < 596) =
   (λp:word64. 65536 <= w2n p)”,
 simp [FUN_EQ_THM] >> gen_tac >> Cases_on `65536 <= w2n p` >> simp [] >>
 simp [word_add_def,w2n_n2w,dimword_64] >> decide_tac);

val live_helper_layout = prove(
 “helperLayout021 (λp:word64. 65536 <= w2n p \/ w2n (p - 0x5d5a0w) < 596)
     0w 256w 4096w”,
 rewrite_tac [live_ex_eq] >> ACCEPT_TAC bridge_layout);

val live_run_layout = prove(
 “runStackLayout021 (λp:word64. 65536 <= w2n p) 256w 0w 4080w”,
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
