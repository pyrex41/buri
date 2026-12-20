open buriL3Path021Theory;

fun reloadPathTac reload_pair =
 rpt gen_tac >> strip_tac >>
 drule_all checked_arithmetic_path >> simp [LET_THM] >> strip_tac >>
 Cases_on `regs 18 && 3w <> 0w \/ y && 3w <> 0w` >>
 Cases_on `fit021 (value021 sub (regs 18) y)` >>
 gvs [byteFunction021_def,arithmeticStepsL3021_def,LET_THM] >>
 `reloadSlots021 m post (post 11)` by fs [frame021_def,reloadSlots021_def] >>
 drule_all reload_pair >> strip_tac >>
 rewrite_tac [numLib.num_CONV “9”,numLib.num_CONV “8”,numLib.num_CONV “16”,numLib.num_CONV “15”,FUNPOW_SUC] >>
 gvs [bareStateL3021_def,hostFrameL3021_def,combinTheory.UPDATE_def];

val reload_path = solve "reload_path" (reloadPathTac reload_pair);
