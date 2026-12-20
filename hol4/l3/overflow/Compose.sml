val clean_tags = prove(
 “!x y:word64. (3w && (x || y) = 0w) <=> (3w && x = 0w /\ 3w && y = 0w)”,
 WORD_DECIDE_TAC);

val _ = solve "overflow_transfer"
 (rpt gen_tac >> rewrite_tac [overflowEntry021_def] >> strip_tac >>
  drule_all checked_arithmetic_path >> simp [LET_THM] >> strip_tac >>
  gvs [byteFunction021_def,arithmeticStepsL3021_def,LET_THM] >>
  `reloadSlots021 m post (post 11)` by
    fs [frame021_def,reloadSlots021_def,transferInput021_def] >>
  drule_all checked_reload_pair >> strip_tac >>
  drule_all checked_retag_or >> strip_tac >>
  drule_all checked_retag_mask >> strip_tac >>
  drule_all checked_retag_branch >> strip_tac >>
  qpat_assum `bareStateL3021 _ _ _ (Next (Next (Next (Next (Next _)))))`
    (fn th =>
      let val args = #2 (strip_comb (concl th))
          val r = List.nth(args,1)
          val s = List.nth(args,3)
      in mp_tac (Q.SPECL [`sub`,`m`,`ex`,`^r`,`regs 18`,`post 11`,`^s`]
                       checked_primitive_transfer)
      end) >>
  impl_tac >- gvs [combinTheory.UPDATE_def,clean_tags] >>
  simp [LET_THM] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “11 + 19”),FUNPOW_ADD] >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“19”,“18”,“17”,“16”,“15”]) >>
  gvs [hostFrameL3021_def,transferRegs021_def,combinTheory.UPDATE_def] >>
  qpat_assum `bareStateL3021 _ _ 0x66196w _` (fn th =>
    let val r = List.nth (#2 (strip_comb (concl th)),1)
    in rpt conj_tac >> TRY (qexists_tac `^r`) >> fs [bareStateL3021_def]
    end));
