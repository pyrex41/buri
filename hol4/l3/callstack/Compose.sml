val overflow_sp = solve "overflow_sp" overflowTac;

val call_sp = solve "call_sp"
 (rpt gen_tac >> simp [callEntry021_def] >> strip_tac >>
  drule_all checked_overflow_transfer >> simp [LET_THM] >> strip_tac >>
  drule_all overflow_sp >> strip_tac >> drule_all checked_overflow_heap >> strip_tac >>
  `r 9 = regs 9 /\ r 2 = regs 2 /\ r 19 = regs 19 /\ r 8 = regs 8 /\
   r 11 = (if sub then 1w else 0w) /\ r 13 = regs 8 + 40w /\
   r 18 = entry_pc021 sub + 254w` by gvs [bareStateL3021_def] >>
  `stubInput021 (transferMem021 SOME m (regs 8) (regs 9) (regs 18) y) ex`
    by simp [transferMem021_def,keep_stub] >>
  mp_tac (Q.SPECL [`transferMem021 SOME m (regs 8) (regs 9) (regs 18) y`,`ex`,
                   `r`,`FUNPOW Next 30 st`] checked_stub_call) >>
  simp [LET_THM] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “3 + 30”),FUNPOW_ADD] >>
  rpt conj_tac >> TRY (qexists_tac `(1 =+ 0x661a0w) ((10 =+ regs 9) r)`) >>
  fs [bareStateL3021_def,combinTheory.UPDATE_def]);

val _ = solve "call_stack"
 (rpt gen_tac >> strip_tac >> drule_all checked_overflow_call >>
  drule_all call_sp >> simp [LET_THM] >> metis_tac []);
