val _ = numLib.prefer_num();
val cpdim = EVAL ``dimword (:64)``;
val cpbound = prove(``!v:word64. w2n v < 2 ** 64``,
  gen_tac >> mp_tac (Q.SPEC `v:word64` (INST_TYPE [alpha |-> ``:64``] w2n_lt)) >> simp[cpdim]);
val cpmask = prove(``!v:word64. copy021_ptr v = (v >>> 3) << 3``,
  rw[copy021_ptr_def] >> CONV_TAC WORD_BIT_EQ_CONV >> decide_tac);
val cpptr = prove(``!v:word64. copy021_ptr v = n2w (8 * (w2n v DIV 8))``,
  gen_tac >> mp_tac (Q.SPECL [`3`,`w2n ((v:word64) >>> 3)`] (INST_TYPE [alpha |-> ``:64``] word_lsl_n2w)) >>
  simp[cpmask,w2n_lsr,Once MULT_COMM]);
val cptag = prove(``!v:word64. copy021_tagged v <=> MEM (w2n v MOD 8) [1;3;5;6]``,
  gen_tac >>
  `v && 7w = (2 -- 0) v` by (CONV_TAC WORD_BIT_EQ_CONV >> decide_tac) >>
  `(2 -- 0) v = n2w (w2n v MOD 8):word64` by
    (mp_tac (Q.SPECL [`2`,`0`,`w2n (v:word64)`] (INST_TYPE [alpha |-> ``:64``] word_bits_n2w)) >>
     simp[bitTheory.BITS_ZERO3]) >>
  `w2n v MOD 8 < 18446744073709551616` by (mp_tac (Q.SPECL [`w2n (v:word64)`,`8`] MOD_LESS) >> decide_tac) >> simp[copy021_tagged_def,n2w_11,cpdim,LESS_MOD]);
val cpnum = prove(``!v:word64. 8 * (w2n v DIV 8) < 2 ** 64``,
 gen_tac >> mp_tac (SPEC_ALL cpbound) >>
 mp_tac (Q.SPEC `w2n (v:word64)` (MATCH_MP DIVISION (DECIDE ``0 < 8``))) >> decide_tac);
val cpsub = prove(``!(x:word64) y. x - y = n2w (w2n x + (2 ** 64 - w2n y))``,
  rpt gen_tac >> rewrite_tac [word_sub_def,word_2comp_def] >>
  mp_tac (Q.SPECL [`w2n (x:word64)`,`dimword (:64) - w2n (y:word64)`] (INST_TYPE [alpha |-> ``:64``] word_add_n2w)) >>
  simp[cpdim]);
(* Half-open interval, including the endpoint at 2 ** 64. *)
val cpmod = prove(``!x y b:num. x < 2 ** 64 /\ y < 2 ** 64 /\ y + b <= 2 ** 64 ==>
  ((x + (2 ** 64 - y)) MOD (2 ** 64) < b <=> y <= x /\ x < y + b)``,
 rpt strip_tac >> Cases_on `x < y`
 >- (`x + (2 ** 64 - y) < 2 ** 64` by decide_tac >>
     asm_simp_tac pure_ss [LESS_MOD] >> decide_tac) >>
 `x + (2 ** 64 - y) = 2 ** 64 + (x - y)` by decide_tac >>
 `x - y < 2 ** 64` by decide_tac >>
 asm_simp_tac pure_ss [ADD_MODULUS_RIGHT,LESS_MOD,EQT_ELIM (EVAL ``0 < 2 ** 64``)] >> decide_tac);
val cpprogram = prove(``!p prog:word64. !bytes. w2n prog + bytes <= 2 ** 64 ==>
 (w2n (p - prog) < bytes <=> w2n prog <= w2n p /\ w2n p < w2n prog + bytes)``,
 rpt strip_tac >> rewrite_tac [cpsub,w2n_n2w] >>
 mp_tac (Q.SPECL [`w2n (p:word64)`,`w2n (prog:word64)`,`bytes:num`] cpmod) >>
 simp[cpdim,cpbound]);
val cpadd = prove(``!p:word64. !n:num. w2n p + n < 2 ** 64 ==>
 w2n (p + n2w n) = w2n p + n``,
 rpt strip_tac >> `n < 2 ** 64` by decide_tac >>
 fs[word_add_def,w2n_n2w,cpdim,LESS_MOD]);
val cpaddr = prove(``!v:word64. w2n (copy021_ptr v) = 8 * (w2n v DIV 8)``,
 gen_tac >> mp_tac (SPEC_ALL cpnum) >> simp[cpptr,w2n_n2w,cpdim,LESS_MOD]);
val cptac = rpt gen_tac >> simp_tac pure_ss [copy021_bounds_def, LET_THM] >>
 strip_tac >> disch_tac >>
 asm_simp_tac pure_ss [copy021_run_def,LET_THM,cptag,cpprogram,cpaddr,cpadd] >>
 rewrite_tac [cpptr,word_add_n2w,GREATER_EQ] >> rpt IF_CASES_TAC >> TRY (REFL_TAC) >> RULE_ASSUM_TAC (REWRITE_RULE [GSYM NOT_LESS]) >> metis_tac [];
val _ = solve "copy_stationary_routes" cptac;
val _ = solve "copy_forwarding_routes" cptac;
