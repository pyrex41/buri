val _ = numLib.prefer_num();
val low = prove(
  ``!v:word64. w2n (v && 7w) = w2n v MOD 8``,
  gen_tac >>
  `v && 7w = (2 -- 0) (n2w (w2n v):word64)` by simp[word_bits_mask] >>
  pop_assum SUBST1_TAC >>
  rewrite_tac[word_bits_n2w,bitTheory.BITS_ZERO3,w2n_n2w] >>
  simp[dimword_64] >> irule LESS_LESS_EQ_TRANS >> qexists_tac `8` >> simp[MOD_LESS]);
val high = prove(
  ``!v:word64. w2n (v && ~~~7w) = 8 * (w2n v DIV 8)``,
  gen_tac >>
  `v && ~~~7w = (v >>> 3) << 3` by WORD_DECIDE_TAC >>
  pop_assum SUBST1_TAC >>
  mp_tac (ISPEC ``v:word64`` w2n_lt) >>
  simp[WORD_MUL_LSL,word_mul_def,w2n_lsr,dimword_64] >> intLib.ARITH_TAC);
val _ = solve "tags_classification_and_decomposition"
 (gen_tac >> rewrite_tac[tags021_tag3_def,tags021_is_ptr_def,tags021_ptr_def,tags021_tagged_def,LET_THM,low,high] >> simp[] >>
  rewrite_tac[GSYM low,n2w_w2n] >> WORD_DECIDE_TAC);
val high_or = prove(``!a b:word64. (a || (b && 7w)) && ~~~7w = a && ~~~7w``,WORD_DECIDE_TAC);
val low_or = prove(``!a b:word64. (a || b) && 7w = (a && 7w) || (b && 7w)``,WORD_DECIDE_TAC);
val _ = solve "tags_aligned_roundtrip"
 (qx_gen_tac `tagbase` >> qx_gen_tac `tagnum` >> strip_tac >>
  `w2n (n2w tagnum:word64) = tagnum` by (simp[dimword_64] >> intLib.ARITH_TAC) >>
  `(n2w tagnum:word64) && 7w = n2w tagnum` by
    (once_rewrite_tac [GSYM w2n_11] >> rewrite_tac[low] >> simp[]) >>
  `(tagbase || n2w tagnum) && ~~~7w = tagbase && ~~~7w` by (mp_tac (Q.SPECL [`tagbase`,`n2w tagnum`] high_or) >> asm_rewrite_tac[]) >>
  rewrite_tac[tags021_ptr_def,tags021_tagged_def,tags021_tag3_def,tags021_is_ptr_def,LET_THM] >>
  conj_tac >- (once_rewrite_tac [GSYM w2n_11] >> asm_rewrite_tac[] >> rewrite_tac[high] >> intLib.ARITH_TAC) >>
  strip_tac >>
  `tagbase && 7w = 0w` by (once_rewrite_tac [GSYM w2n_11] >> rewrite_tac[low] >> simp[]) >>
  `(tagbase || n2w tagnum) && 7w = n2w tagnum` by (rewrite_tac[low_or] >> asm_rewrite_tac[] >> simp[]) >>
  `w2n (tagbase || n2w tagnum) = w2n tagbase + tagnum` by
   (mp_tac (Q.SPEC `tagbase || n2w tagnum` high) >>
    mp_tac (Q.SPEC `tagbase || n2w tagnum` low) >>
    asm_rewrite_tac[] >> rewrite_tac[high] >> intLib.ARITH_TAC) >>
  asm_rewrite_tac[] >> simp[] >>
  mp_tac (ISPEC ``tagbase:word64`` w2n_lt) >> rewrite_tac[dimword_64] >> intLib.ARITH_TAC);
