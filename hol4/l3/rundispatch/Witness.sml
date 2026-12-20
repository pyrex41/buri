val dispatch_witness = solve "dispatch_witness"
 (rpt gen_tac >> strip_tac >>
  `TAKE 20 image = runPrefix021` by
   (qpat_x_assum `TAKE 56 image = _` (fn th => ONCE_REWRITE_TAC
      [GSYM (PURE_REWRITE_RULE [th] (ISPECL [“56:num”,“image:word8 list”] TAKE_DROP))]) >>
    EVAL_TAC) >>
  mp_tac (Q.SPECL [`sub`,`image`,`table`,`ret`] checked_run_live_witness) >>
  simp [arithmeticDispatch021_def]);
