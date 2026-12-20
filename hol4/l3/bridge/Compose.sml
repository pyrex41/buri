val arithmetic_count = prove(
 “!sub. prologueCount021 (if sub then 1w else 0w) = 2w /\
        w2n ((if sub then 1w else 0w):word64) < 149”,
 Cases >> EVAL_TAC);

val protected = prove(
 “!ex fp vm sp p. helperLayout021 ex fp vm sp /\ helperLive021 ex fp p ==>
    stackLive021 ex vm fp p /\ 4 <= w2n (p - (vm + 968w))”,
 simp [helperLayout021_def] >> rpt strip_tac >-
   fs [stackLive021_def,helperLive021_def] >> metis_tac []);

fun runTac install =
 rpt gen_tac >> strip_tac >>
 drule_all install >> simp [LET_THM] >> strip_tac >>
 fs [bridgeEntry021_def] >>
 drule_all checked_primitive_prologue >>
 simp [LET_THM,arithmetic_count,prologueMem021_def] >> strip_tac >>
 `!p. helperLive021 ex (regs 8) p ==>
    bridgeMem021 SOME m regs y p = m p /\
    (FUNPOW Next 16 (FUNPOW Next 33 st)).MEM8 p = st.MEM8 p`
 by (rpt strip_tac >> drule_all protected >> strip_tac >>
     fs [bridgeMem021_def] >> metis_tac []) >>
 `helperImage021 image (bridgeMem021 SOME m regs y) ex` by
   (mp_tac (Q.SPECL [`image`,`m`,`bridgeMem021 SOME m regs y`,`ex`,`regs 8`] image_keep) >>
    simp []) >>
 drule_all checked_overflow_call >> simp [LET_THM] >> strip_tac >>
 rewrite_tac [GSYM (EVAL “16 + 33”),FUNPOW_ADD] >>
 fs [bridgeMem021_def,callMem021_def,selectorRegs021_def,combinTheory.UPDATE_APPLY] >>
 rpt conj_tac >>
 TRY (qpat_x_assum `bareStateL3021 _ _ 0x1da80w _` (fn th =>
   let val rr = List.nth (#2 (strip_comb (concl th)),1)
   in qexists_tac `^rr` >> ACCEPT_TAC th end)) >>
 fs [bareStateL3021_def,combinTheory.UPDATE_APPLY];
val overflow_run = solve "overflow_run" (runTac helper_install);
