val sd_frame = prove(
 “!st src imm d a v.
   (MCSR st).mcpuid.ArchBase = 2w /\ (MCSR st).mstatus.VM = 0w /\
   GPR src st + sw2sw imm = a /\ a && 7w = 0w /\ GPR d st = v ==>
   dfn'SD (src,d,imm) st = (st with MEM8 := storeLE021 I st.MEM8 a v)”,
 rpt gen_tac >> strip_tac >>
 ‘((2 >< 0) a :word3) = 0w /\ (w2w ((63 >< 3) a:61 word):word64) << 3 = a’ by
   (qpat_x_assum ‘a && 7w = 0w’ mp_tac >> blastLib.BBLAST_TAC) >>
 fs [WORD_ADD_COMM] >>
 simp [dfn'SD_def,in32BitMode_def,curArch_def,architecture_def,
       translateAddr_def,vmType_def,LET_THM,rawWriteData_def,
       write'MEM_def,storeLE021_def]);
