val _ = solve "selector_arithmetic"
 (Cases >> rpt gen_tac >> simp [selectorTable021_def] >> strip_tac >>
  qpat_x_assum `!i. i < 149 ==> _` (fn th =>
     mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >>
  simp [selectorArities021_def] >> rpt strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`,`2w`] (DB.fetch "-" "checked_selector_lookup")) >>
  simp []);
