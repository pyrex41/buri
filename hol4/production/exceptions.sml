val _ = solve "exception_success"
 (Cases_on `exc` >> simp[exception021_words_def,exception021_block_def] >> rpt gen_tac >>
  strip_tac >> qpat_x_assum `LENGTH _ = LENGTH _` kall_tac >>
  PURE_REWRITE_TAC [exception021_make_def,GSYM APPEND_ASSOC,LET_THM,APPEND] >>
  asm_simp_tac (srw_ss()) [exception021_words_def,
       exception021_finish_def,LET_THM,TAKE_APPEND1,EL_APPEND_EQN,DECIDE ``!n:num. ~(n+1 < n)``] >>
  rpt conj_tac >>
  TRY (CONV_TAC SYM_CONV >> irule WORD_ADD_OR) >>
  qpat_x_assum `_ && _ = _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
  blastLib.BBLAST_TAC);

val _ = solve "exception_null"
 (Cases_on `exc` >> simp[exception021_words_def] >> rpt strip_tac >>
  qpat_x_assum `LENGTH _ = LENGTH _` kall_tac >>
  PURE_REWRITE_TAC [exception021_make_def,GSYM APPEND_ASSOC,LET_THM,APPEND] >>
  asm_simp_tac (srw_ss()) [exception021_words_def,
       exception021_finish_def,LET_THM,TAKE_APPEND1]);
