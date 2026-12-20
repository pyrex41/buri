val prefix_code = prove(
 “!image m ex. helperImage021 image m ex /\ TAKE 20 image = runPrefix021 ==>
    runStackCode021 m ex /\ runLimitCode021 m ex”,
 rpt gen_tac >> strip_tac >>
 simp [runStackCode021_def,runLimitCode021_def,runStackBytes021_def] >>
 prefixBytes 0 20 “runPrefix021” >>
 simp [runPrefix021_def]);
