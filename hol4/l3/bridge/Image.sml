val code_keep = prove(
 “!m m' ex fp.
    (!p. helperLive021 ex fp p ==> m' p = m p) /\
    selectorCode021 m ex /\ enterCode021 m ex ==>
    selectorCode021 m' ex /\ enterCode021 m' ex”,
 simp [selectorCode021_def,enterCode021_def,selectorBytes021_def,enterBytes021_def] >>
 strip_tac >> rpt gen_tac >> strip_tac >>
 `!p. ex p ==> m' p = m p` by metis_tac [helperLive021_def] >>
 asm_simp_tac (srw_ss()) []);

val table_addr = prove(
 “!i:word64. i <+ 149w ==>
    let a = 0x60590w + (i << 4) in
    (a - 0x60588w <+ 2384w) /\ (a + 1w - 0x60588w <+ 2384w) /\
    (a + 2w - 0x60588w <+ 2384w) /\ (a + 3w - 0x60588w <+ 2384w)”,
 simp [LET_THM] >> blastLib.BBLAST_TAC);

val slot_keep = prove(
 “!m m' ex fp i raw.
    (!p. helperLive021 ex fp p ==> m' p = m p) /\
    w2n i < 149 /\ selectorSlot021 m i raw ==>
    selectorSlot021 m' i raw”,
 rpt gen_tac >> strip_tac >>
 `!p. w2n (p - 0x60588w) < 2384 ==> m' p = m p` by metis_tac [helperLive021_def] >>
 mp_tac (Q.SPEC `i` table_addr) >>
 simp [WORD_LO,LET_THM] >> strip_tac >>
 fs [selectorSlot021_def,EVAL “readLE021 4 m a”]);

val prologue_slot = prove(
 “!m m' ex fp i.
    (!p. helperLive021 ex fp p ==> m' p = m p) /\
    w2n i < 149 /\ selectorTable021 m ==>
    selectorSlot021 m' i (EL (w2n i) selectorArities021)”,
 rpt gen_tac >> strip_tac >>
 qpat_x_assum `selectorTable021 _` (mp_tac o Q.SPEC `w2n (i:word64)` o REWRITE_RULE [selectorTable021_def]) >>
 asm_simp_tac bool_ss [n2w_w2n] >> strip_tac >>
 metis_tac [slot_keep]);

val image_keep = prove(
 “!image m m' ex fp. helperImage021 image m ex /\
    (!p. helperLive021 ex fp p ==> m' p = m p) ==> helperImage021 image m' ex”,
 rpt gen_tac >> rewrite_tac [helperImage021_def] >> strip_tac >>
 drule_all code_keep >> strip_tac >>
 `!p. ex p ==> m' p = m p` by metis_tac [helperLive021_def] >>
 rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >-
   fs [stackCode021_def,stackBytes021_def] >-
   fs [epilogueCode021_def,epilogueBytes021_def] >-
   (rw [selectorTable021_def] >>
    `i < dimword (:64)` by (pop_assum mp_tac >> EVAL_TAC >> decide_tac) >>
    mp_tac (Q.SPECL [`m`,`m'`,`ex`,`fp`,`n2w i`] prologue_slot) >>
    simp [w2n_n2w,LESS_MOD]) >>
 metis_tac []);
