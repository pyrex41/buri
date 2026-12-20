val table_byte = prove(
 “!table m i k. runTable021 table m /\ w2n (i:word64) < 149 /\ k < 4 ==>
    m (0x5d5a0w + (i << 2) + n2w k) = SOME (EL (4 * w2n i + k) table)”,
 rpt gen_tac >> rewrite_tac [runTable021_def] >> strip_tac >>
 `4 * w2n i + k < 596 /\ 4 * w2n i + k < dimword (:64)` by
   (simp [dimword_64] >> decide_tac) >>
 `i << 2 = n2w (4 * w2n i)` by
   (mp_tac (Q.SPECL [`2`,`w2n (i:word64)`] (INST_TYPE [alpha |-> ``:64``] word_lsl_n2w)) >>
    simp [] >> metis_tac [MULT_COMM]) >>

 `(0x5d5a0w + (i << 2) + n2w k) - 0x5d5a0w = n2w (4 * w2n i + k)` by
    (PURE_REWRITE_TAC [GSYM word_add_n2w] >> simp []) >>
 qpat_x_assum `!p. _` (mp_tac o Q.SPEC `0x5d5a0w + (i << 2) + n2w k`) >>
 qpat_x_assum `i << 2 = _` kall_tac >>
 asm_simp_tac bool_ss [w2n_n2w,LESS_MOD]);

val table_lookup = solve "table_lookup"
 (rpt gen_tac >> strip_tac >>
  map_every (fn k =>
    mp_tac (Q.SPECL [`table`,`m`,`i`,k] table_byte) >> simp [] >> strip_tac)
    [`0`,`1`,`2`,`3`] >>
  simp [runSlot021_def,runOffset021_def,LET_THM,EVAL “readLE021 4 m a”] >>
  blastLib.BBLAST_TAC);
