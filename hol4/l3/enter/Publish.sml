val publish_outside = prove(
 “!a p put m v. 4 <= w2n (p - a) ==> publish32_021 put m a v p = m p”,
 rw [publish32_021_def,combinTheory.UPDATE_def] >> gvs []);

val publish_code = prove(
 “!m ex sp a v. enterCode021 m ex /\ enterLayout021 sp a ==>
    enterCode021 (publish32_021 SOME m a v) ex”,
 rpt gen_tac >> simp [enterCode021_def,enterLayout021_def,enterBytes021_def] >>
 strip_tac >> simp [publish_outside]);

val publish_agree = prove(
 “!m mem a v. (!p b. m p = SOME b ==> mem p = b) ==>
   !p b. publish32_021 SOME m a v p = SOME b ==> publish32_021 I mem a v p = b”,
 rpt gen_tac >> strip_tac >> rpt gen_tac >>
 simp [publish32_021_def,combinTheory.UPDATE_def] >>
 rpt (IF_CASES_TAC >> simp []) >> metis_tac []);

val publish_count = solve "publish_count"
 (rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs 2`,`regs 8 + 968w`,`regs 10`] publish_code) >> simp [] >> strip_tac >>
  `(regs 8 + 968w) && 7w = 0w` by fs [enterLayout021_def] >>
  drule_all (enterFetch “0x1da64w:word64” “riscv$Word 0x3ca42423w” “4w:word64”) >>
  strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
  mp_tac (Q.SPECL [`s`,`regs 8 + 968w`] sw_publish) >>
  simp [] >> strip_tac >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x3ca42423w”,asSImm12_def,
         Run_def,quiet,changed,timer_fields,mem_fields] @ updates) >>
  match_mp_tac publish_agree >> fs []);
