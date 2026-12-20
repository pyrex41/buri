val sw_clear = prove(
 “!st a. (MCSR st).mcpuid.ArchBase = 2w /\ (MCSR st).mstatus.VM = 0w /\
   GPR 8w st + 968w = a /\ a && 7w = 0w ==>
   dfn'SW (8w,0w,968w) st = (st with MEM8 := clear32_021 I st.MEM8 a)”,
 rpt gen_tac >> strip_tac >>
 ‘((2 >< 0) a :word3) = 0w /\ ((1 >< 0) a :word2) = 0w /\
  (w2w ((63 >< 3) a:61 word):word64) << 3 = a’ by
   (qpat_x_assum ‘a && 7w = 0w’ mp_tac >> blastLib.BBLAST_TAC) >>
 ‘GPR 0w st = 0w’ by simp [GPR_def] >>
 fs [WORD_ADD_COMM] >>
 simp [dfn'SW_def,in32BitMode_def,curArch_def,architecture_def,
       translateAddr_def,vmType_def,LET_THM,rawWriteData_def,
       write'MEM_def,MEM_def,clear32_021_def] >>
 AP_THM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >>
 simp [FUN_EQ_THM,combinTheory.UPDATE_def] >> gen_tac >> rpt IF_CASES_TAC >> gvs [] >> blastLib.BBLAST_TAC);
