val code_keep = prove(
 “!m m' ex vm fp.
    (!p. stackLive021 ex vm fp p ==> m' p = m p) /\
    selectorCode021 m ex /\ enterCode021 m ex ==>
    selectorCode021 m' ex /\ enterCode021 m' ex”,
 simp [selectorCode021_def,enterCode021_def,selectorBytes021_def,enterBytes021_def] >>
 strip_tac >> rpt gen_tac >> strip_tac >>
 `!p. ex p ==> m' p = m p` by metis_tac [stackLive021_def] >>
 asm_simp_tac (srw_ss()) []);

val table_addr = prove(
 “!i:word64. i <+ 149w ==>
    let a = 0x60590w + (i << 4) in
    (a - 0x60588w <+ 2384w) /\ (a + 1w - 0x60588w <+ 2384w) /\
    (a + 2w - 0x60588w <+ 2384w) /\ (a + 3w - 0x60588w <+ 2384w)”,
 simp [LET_THM] >> blastLib.BBLAST_TAC);

val slot_keep = prove(
 “!m m' ex vm fp i raw.
    (!p. stackLive021 ex vm fp p ==> m' p = m p) /\
    w2n i < 149 /\ selectorSlot021 m i raw ==>
    selectorSlot021 m' i raw”,
 rpt gen_tac >> strip_tac >>
 `!p. w2n (p - 0x60588w) < 2384 ==> m' p = m p` by metis_tac [stackLive021_def] >>
 mp_tac (Q.SPEC `i` table_addr) >>
 simp [WORD_LO,LET_THM] >> strip_tac >>
 fs [selectorSlot021_def,EVAL “readLE021 4 m a”]);

val prologue_slot = prove(
 “!m m' ex vm fp i.
    (!p. stackLive021 ex vm fp p ==> m' p = m p) /\
    w2n i < 149 /\ selectorTable021 m ==>
    selectorSlot021 m' i (EL (w2n i) selectorArities021)”,
 rpt gen_tac >> strip_tac >>
 qpat_x_assum `selectorTable021 _` (mp_tac o Q.SPEC `w2n (i:word64)` o REWRITE_RULE [selectorTable021_def]) >>
 asm_simp_tac bool_ss [n2w_w2n] >> strip_tac >>
 metis_tac [slot_keep]);

val select_live = prove(
 “!m m' ex vm fp regs st.
    (!p. stackLive021 ex vm fp p ==> m' p = m p) /\
    selectorTable021 m /\ selectorCode021 m' ex /\ bareStateL3021 m' regs 0x1da46w st ==>
    let i = regs 11 in
    let post = FUNPOW Next (if w2n i < 149 then 9 else 4) st in
    bareStateL3021 m' (selectorRegs021 regs (prologueCount021 i)
      (if w2n i < 149 then 0x60588w else 148w)) 0x1da64w post /\
    hostFrameL3021 st post”,
 rpt gen_tac >> strip_tac >> Cases_on `w2n (regs 11) < 149` >>
 simp [LET_THM,prologueCount021_def] >-
  (drule_all prologue_slot >> strip_tac >>
   drule_all checked_selector_lookup >> simp [LET_THM]) >>
 `149 <= w2n (regs 11)` by decide_tac >>
 drule_all checked_selector_oob >> simp [LET_THM]);
