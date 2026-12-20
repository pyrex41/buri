val li = solve "entry_li"
 (rpt gen_tac >> strip_tac >> imp_res_tac entry_fetch >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  simp ([Next_def, LET_THM, clean_fields, EVAL “DecodeRVC 0x4309w”,
         Run_def,dfn'ADDI_def,write'GPR_def,quiet,changed,timer_fields,
         countRegsL3021_def] @ updates) >>
  rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val beq = solve "entry_beq"
 (rpt gen_tac >> strip_tac >> imp_res_tac guard_fetch >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  Cases_on `regs 12 = regs 6` >>
  simp ([Next_def, LET_THM, clean_fields, EVAL “Decode 0x660463w”,
         Run_def,dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,
         branchTo_def,quiet,changed,timer_fields] @ updates));

val pair = solve "arity_pair"
 (rpt gen_tac >> strip_tac >>
  drule_all li >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`countRegsL3021 regs`,`Next st`] beq) >>
  simp [countRegsL3021_def] >> strip_tac >>
  fs [hostFrameL3021_def]);

val _ = solve "arity_wrong"
 (rpt gen_tac >> strip_tac >> drule_all pair >> simp [] >> strip_tac >>
  mp_tac (Q.SPECL [`sub`,`m`,`ex`,`Next (Next st)`] checked_bare_jal) >>
  fs [bareBlockL3021_def,bareStateL3021_def] >> metis_tac []);
