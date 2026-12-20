val low63 = prove(
  “!x:word64. ((x << 8 || 63w) && 255w) = 63w”,
  blastLib.BBLAST_TAC);
val strip63 = prove(
  “!x y:word64. ((x << 8 || 63w) = (y << 8 || 63w)) <=> (x << 8 = y << 8)”,
  blastLib.BBLAST_TAC);
val _ = solve "other_tag" (simp[fallthrough021_def] >> metis_tac[]);
val _ = solve "other_header" (rewrite_tac[fallthrough021_def] >> blastLib.BBLAST_TAC);
val _ = solve "foreign" (
  rpt strip_tac >>
  simp[fallthrough021_def,low63,strip63] >>
  simp[word_lsl_n2w,dimword_def] >>
  ‘a * 256 < 18446744073709551616 /\ n * 256 < 18446744073709551616’ by (fs[] >> rpt (pop_assum mp_tac) >> decide_tac) >>
  simp[LESS_MOD]);
