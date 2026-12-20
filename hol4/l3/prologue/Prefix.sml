val prefix = prove(
 “!m ex regs st. prologueEntry021 m ex regs st ==>
    let i = regs 11 in
    let post = FUNPOW Next (if w2n i < 149 then 12 else 7) st in
    let sp = regs 2 - 16w in
    let m' = stackMem021 SOME m (regs 2) (regs 8) (regs 1) in
    let r = selectorRegs021 ((2 =+ sp) regs) (prologueCount021 i)
              (if w2n i < 149 then 0x60588w else 148w) in
    bareStateL3021 m' r 0x1da64w post /\ enterCode021 m' ex /\
    enterLayout021 (r 2) (r 8 + 968w) /\ epilogueFrame021 m' sp (regs 8) (regs 1) /\
    (!p. stackLive021 ex (regs 10) (regs 8) p ==> m' p = m p /\ post.MEM8 p = st.MEM8 p) /\
    post.MEM8 = stackMem021 I st.MEM8 (regs 2) (regs 8) (regs 1) /\ post.procID = st.procID /\
    post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”,
 rpt gen_tac >> rewrite_tac [prologueEntry021_def] >> strip_tac >>
 drule_all checked_primitive_stack >> simp [LET_THM] >> strip_tac >>
 `!p. stackLive021 ex (regs 10) (regs 8) p ==>
   stackMem021 SOME m (regs 2) (regs 8) (regs 1) p = m p` by simp [] >>
 drule_all code_keep >> strip_tac >>
 drule_all select_live >> simp [LET_THM,combinTheory.UPDATE_APPLY] >> strip_tac >>
 `(if w2n (regs 11) < 149 then 12 else 7) =
   (if w2n (regs 11) < 149 then 9 else 4) + 3` by
   (Cases_on `w2n (regs 11) < 149` >> simp []) >>
 pop_assum (fn th => once_rewrite_tac [th]) >>
 rewrite_tac [FUNPOW_ADD] >>
 fs [hostFrameL3021_def,selectorRegs021_def,combinTheory.UPDATE_APPLY]);
