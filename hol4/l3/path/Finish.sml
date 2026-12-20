val prefix = prove(
 “!sub m ex regs k.
    fullBlock021 sub m ex /\ regs 12 = 2w ==>
    byteRun021 (SUC (SUC k)) m ex (entry_pc021 sub) regs =
    byteRun021 k m ex (entry_pc021 sub + 10w) (countRegsL3021 regs)”,
 Cases >> rpt gen_tac >> simp [fullBlock021_def] >> strip_tac >>
 simp (byteRun021_def::entry_pc021_def::countRegsL3021_def::FUN_EQ_THM::
       (addSteps @ subSteps)) >> AP_TERM_TAC >> simp [FUN_EQ_THM,countRegsL3021_def]);

val length_split = prove(
 “!sub x y. arithmeticStepsL3021 sub x y =
      SUC (SUC (arithmeticStepsL3021 sub x y - 2))”,
 rw [arithmeticStepsL3021_def]);

val arithmetic_path = solve "arithmetic_path"
 (rpt gen_tac >> strip_tac >>
  `regs 12 = 2w` by fs [frame021_def] >>
  `byteFunction021 sub m ex regs y ret` by
    (irule checked_installed_function >> fs [fullBlock021_def] >> metis_tac []) >>
  drule_all checked_arity_pair >> simp [] >> strip_tac >>
  drule_all covered >> strip_tac >>
  mp_tac (Q.SPECL [`arithmeticStepsL3021 sub (regs 18) y - 2`,
    `sub`,`m`,`ex`,`entry_pc021 sub + 10w`,`countRegsL3021 regs`,
    `Next (Next st)`] follow_body) >>
  simp [LET_THM] >> strip_tac >>
  map_every qexists_tac [`dest`,`post`] >>
  once_rewrite_tac [length_split] >>
  simp [prefix,FUNPOW] >> metis_tac [frame_trans]);

val _ = solve "register_outcome"
 (rpt gen_tac >> strip_tac >>
  drule_all arithmetic_path >> simp [LET_THM] >> strip_tac >>
  Cases_on `regs 18 && 3w <> 0w \/ y && 3w <> 0w` >>
  Cases_on `fit021 (value021 sub (regs 18) y)` >>
  gvs [byteFunction021_def,arithmeticStepsL3021_def,LET_THM,bareStateL3021_def]);
