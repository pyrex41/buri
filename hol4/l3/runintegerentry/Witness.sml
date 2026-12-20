val integer_witness = solve "integer_witness"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`image`,`table`,`ret`] checked_dispatch_witness) >>
  simp [integerEntry021_def]);
