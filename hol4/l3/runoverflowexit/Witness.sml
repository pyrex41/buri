val exit_witness = solve "exit_witness"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`image`,`table`,`ret`] checked_integer_witness) >>
  fs [overflowExitEntry021_def,integerEntry021_def,exitSites021_def]);
