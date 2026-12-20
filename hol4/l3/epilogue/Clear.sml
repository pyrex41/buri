val clear_agree = prove(
 “!m mem a. (!p b. m p = SOME b ==> mem p = b) ==>
   !p b. clear32_021 SOME m a p = SOME b ==> clear32_021 I mem a p = b”,
 rpt gen_tac >> strip_tac >> rpt gen_tac >>
 simp [clear32_021_def,combinTheory.UPDATE_def] >>
 rpt (IF_CASES_TAC >> simp []) >> metis_tac []);

val clear_count = solve "clear_count"
 (rpt gen_tac >> strip_tac >>
  drule_all (epiFetch “0x1da72w:word64” “riscv$Word 0x3c042423w” “4w:word64”) >>
  strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
  mp_tac (Q.SPECL [`s`,`regs 8 + 968w`] sw_clear) >>
  simp [] >> strip_tac >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x3c042423w”,asSImm12_def,
         Run_def,quiet,changed,timer_fields,mem_fields] @ updates) >>
  match_mp_tac clear_agree >> fs []);
