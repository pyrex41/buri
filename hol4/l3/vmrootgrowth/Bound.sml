local
 val overwrite = prove(
  “!r:num->word64. !a b c d.
   (14 =+ a) ((9 =+ b) ((14 =+ c) ((9 =+ d) r))) =
   (14 =+ a) ((9 =+ b) r)”,
  rw [FUN_EQ_THM,combinTheory.UPDATE_def] >> gvs [])
 val plus = prove(“!i. 3 * SUC i = 3 + 3 * i”,decide_tac)
in
val _ = solve "vm_root_growth_bounded"
 (rpt gen_tac >> strip_tac >>
  Q.SUBGOAL_THEN `!i. i < n ==>
    bareStateL3021 m
      ((14 =+ n2w (cap * 2 ** SUC i))
       ((9 =+ n2w (cap * 2 ** i)) regs))
      (if i + 1 < n then 0x110e8w else 0x110f0w)
      (FUNPOW Next (3 * SUC i) st) /\
    hostFrameL3021 st (FUNPOW Next (3 * SUC i) st)` assume_tac
   >- (Induct >> strip_tac >-
     (drule_all growth_step >>
      ‘regs 14 = n2w cap’ by metis_tac [n2w_w2n] >>
      ‘(cap < target <=> 1 < n)’ by
       (qpat_x_assum `!i. i + 1 < n ==> _` (mp_tac o Q.SPEC `0`) >>
        Cases_on `n = 1` >> fs [] >> decide_tac) >>
      simp [LET_THM,WORD_LO] >>
      simp [word_lsl_n2w]) >>
    ‘i < n’ by decide_tac >>
    qpat_x_assum `i < n ==> _` mp_tac >> simp [] >> strip_tac >>
    ‘i + 1 < n’ by decide_tac >>
    fs [] >>
    qpat_assum `bareStateL3021 _ _ _ (FUNPOW _ _ _)`
      (fn th => qpat_assum `vmRootGrowthCode021 _ _` (fn code => mp_tac (MATCH_MP growth_step (CONJ code th)))) >>
    ‘cap * 2 ** SUC i < 2 ** 64’ by (qpat_assum `!j. j <= n ==> _` (mp_tac o Q.SPEC `SUC i`) >> simp [] >> decide_tac) >>
    ‘(cap * 2 ** SUC i < target <=> SUC i + 1 < n)’ by
      (Cases_on `SUC i + 1 < n` >- simp [] >>
       ‘n - 1 = SUC i’ by decide_tac >> fs []) >>
    simp [LET_THM,WORD_LO,combinTheory.UPDATE_APPLY,overwrite,word_lsl_n2w,
          w2n_n2w,dimword_64,MOD_LESS] >>
    rewrite_tac [Q.SPEC `SUC i` plus,FUNPOW_ADD] >>
    ‘cap * 2 ** SUC (SUC i) = 2 * (cap * 2 ** SUC i)’ by (rewrite_tac [CONJUNCT2 EXP] >> CONV_TAC (AC_CONV (MULT_ASSOC,MULT_COMM))) >>
    fs [hostFrameL3021_def] >> strip_tac >> fs []) >>
  pop_assum (mp_tac o Q.SPEC `n - 1`) >>
  ‘SUC (n - 1) = n’ by decide_tac >>
  ‘n - 1 < n’ by decide_tac >>
  simp [LET_THM,hostFrameL3021_def] >> rw [] >> fs [])
end;
