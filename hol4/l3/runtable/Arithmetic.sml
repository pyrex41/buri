val prefix_offset = prove(
 “!table. arithmeticPrefix021 table ==>
    runOffset021 table 0w = 0xfffc0694w /\ runOffset021 table 1w = 0xfffc0694w”,
 gen_tac >> rewrite_tac [arithmeticPrefix021_def] >> strip_tac >>
 pop_assum (fn th => ONCE_REWRITE_TAC
    [GSYM (PURE_REWRITE_RULE [th] (ISPECL [“8:num”,“table:word8 list”] TAKE_DROP))]) >>
 EVAL_TAC);

val arithmetic_slots = solve "arithmetic_slots"
 (rpt gen_tac >> strip_tac >>
  drule prefix_offset >> strip_tac >>
  drule table_lookup >> disch_then (mp_tac o Q.SPEC `i`) >>
  gvs [] >> EVAL_TAC);
