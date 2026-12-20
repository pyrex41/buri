val vm_root_fields = solve "vm_root_fields"
 (rpt gen_tac >> strip_tac >>
  drule_all vm_root_fields_step13 >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(13 =+ root13) regs`,`Next st`,`vm`,`root14`] vm_root_fields_step14) >>
  simp [combinTheory.UPDATE_def] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(14 =+ root14) ((13 =+ root13) regs)`,`Next (Next st)`,`vm`,`root10`] vm_root_fields_step10) >>
  simp [combinTheory.UPDATE_def] >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  fs [LET_THM,hostFrameL3021_def,combinTheory.UPDATE_def]);
