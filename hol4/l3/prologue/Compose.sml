val _ = solve "primitive_prologue"
 (rpt gen_tac >> strip_tac >>
  drule_all prefix >> simp [LET_THM] >> strip_tac >>
  drule_all checked_primitive_enter >> simp [LET_THM] >> strip_tac >>
  `(if w2n (regs 11) < 149 then 16 else 11) =
    4 + (if w2n (regs 11) < 149 then 12 else 7)` by
    (Cases_on `w2n (regs 11) < 149` >> simp []) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  rewrite_tac [FUNPOW_ADD] >>
  fs [prologueMem021_def,epilogueFrame021_def,selectorRegs021_def,
      combinTheory.UPDATE_APPLY] >>
  rpt strip_tac >> metis_tac []);
