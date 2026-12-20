open buriL3Path021Theory;

fun retagPathTac retag_or retag_mask retag_branch =
 let
   val tags = prove(
    “!x y:word64. (3w && (x || y) = 0w) <=> (3w && x = 0w /\ 3w && y = 0w)”,
    WORD_DECIDE_TAC)
 in
   rpt gen_tac >> strip_tac >>
   drule_all checked_arithmetic_path >> simp [LET_THM] >> strip_tac >>
   Cases_on `regs 18 && 3w <> 0w \/ y && 3w <> 0w` >>
   Cases_on `fit021 (value021 sub (regs 18) y)` >>
   gvs [byteFunction021_def,arithmeticStepsL3021_def,LET_THM] >>
   `reloadSlots021 m post (post 11)` by fs [frame021_def,reloadSlots021_def] >>
   drule_all checked_reload_pair >> strip_tac >>
   drule_all retag_or >> strip_tac >>
   drule_all retag_mask >> strip_tac >>
   drule_all retag_branch >> strip_tac >>
   rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV
      [“12”,“11”,“10”,“9”,“8”,“19”,“18”,“17”,“16”,“15”]) >>
   gvs [bareStateL3021_def,hostFrameL3021_def,combinTheory.UPDATE_def,tags] >> IF_CASES_TAC >> gvs []
 end;

val retag_path = solve "retag_path" (retagPathTac retag_or retag_mask retag_branch);
