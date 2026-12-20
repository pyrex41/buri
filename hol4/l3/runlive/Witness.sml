val run_live_witness = solve "run_live_witness"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`image`,`table`,`ret`]
    (INST [“text:word8 list” |-> “[]:word8 list”] live_model)) >>
  simp [] >> metis_tac []);
