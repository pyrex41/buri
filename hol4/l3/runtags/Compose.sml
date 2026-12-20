fun tagPair mask branch =
 rpt gen_tac >> strip_tac >> drule_all mask >> strip_tac >>
 drule_all branch >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 rewrite_tac [numLib.num_CONV “2”,numLib.num_CONV “1”,FUNPOW_SUC,CONJUNCT1 FUNPOW] >>
 fs [LET_THM,hostFrameL3021_def];

val run_tag_first = solve "run_tag_first" (tagPair mask_first branch_first);
val run_tag_second = solve "run_tag_second" (tagPair mask_second branch_second);

val run_tags = solve "run_tags"
 (rpt gen_tac >> strip_tac >>
  Cases_on `regs 12 && 3w = 0w` >>
  drule_all run_tag_first >> fs [LET_THM] >> strip_tac >> simp [] >>
  drule_all run_tag_second >> simp [LET_THM,combinTheory.UPDATE_APPLY] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “2 + 2”),FUNPOW_ADD] >>
  fs [hostFrameL3021_def]);
