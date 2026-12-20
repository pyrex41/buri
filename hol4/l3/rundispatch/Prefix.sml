val dispatch_code = prove(
 “!image m ex. helperImage021 image m ex /\ TAKE 56 image = dispatchPrefix021 ==>
    runSelectorCode021 m ex /\ runTransferCode021 m ex”,
 rpt gen_tac >> strip_tac >>
 simp [runSelectorCode021_def,runTransferCode021_def,runSelectorBytes021_def,runTransferBytes021_def] >>
 prefixBytes 20 36 “dispatchPrefix021” >>
 simp [dispatchPrefix021_def,runPrefix021_def,runSelectorBytes021_def,runTransferBytes021_def]);

val after_frame = prove(
 “!m m' vm hp fp x y ex sp.
   runOperands021 m vm hp fp x y /\
   (!p. runStackLive021 ex vm fp sp p ==> m' p = m p) ==>
   runOperands021 m' vm hp fp x y”,
 rpt gen_tac >> strip_tac >>
 match_mp_tac checked_operands_stable >> qexists_tac `m` >>
 simp [] >> rpt strip_tac >>
 `runStackLive021 ex vm fp sp p`
    by (simp [runStackLive021_def,stackLive021_def] >> decide_tac) >>
 metis_tac []);
