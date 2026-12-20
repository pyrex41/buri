val bit_cases = prove(“!v:word64. v && 1w = 0w \/ v && 1w = 1w”,blastLib.BBLAST_TAC);
val shift4 = prove(“!v:word64. v << 4 = v * 16w”,simp [WORD_MUL_LSL]);
val _ = solve "raise_quiet_nonempty"
 (rpt gen_tac >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `regs 8 = vm` (SUBST_ALL_TAC o SYM) >>
  drule_all qfirst >> strip_tac >>
  drule_all qld >> strip_tac >>
  drule_all qshift >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  drule_all qadd >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  qpat_assum `bareStateL3021 _ _ 0x1c51cw _` (fn th =>
   case snd (strip_comb (concl th)) of
     [m,r,_,s] => mp_tac (SPECL [m,“ex:word64 -> bool”,r,s,“fpbyte:word64”] qlbu)
   | _ => raise Fail "unexpected bareStateL3021 application") >>
  impl_tac >- (asm_rewrite_tac [] >> PURE_REWRITE_TAC [combinTheory.UPDATE_APPLY] >> simp [] >>
    fs [GSYM shift4]) >> strip_tac >>
  drule_all qand >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  drule_all qli >> strip_tac >>
  drule_all qlast >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“8”,“7”,“6”,“5”,“4”,“3”,“2”,“1”]) >>
  mp_tac (Q.SPEC `fpbyte` bit_cases) >> strip_tac >>
  fs [hostFrameL3021_def,combinTheory.UPDATE_APPLY] >>
  qpat_x_assum `bareStateL3021 _ _ _ (Next (Next (Next (Next (Next (Next (Next (Next st))))))))`
    mp_tac >>
  simp [bareStateL3021_def,combinTheory.UPDATE_def] >> rpt strip_tac >> simp [] >> rw [] >> gvs []);
