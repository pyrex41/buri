val root_frame_layout = prove(
 “raiseFrameLayout021 (λp:word64. 65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368)) 256w 3904w”,
 simp [raiseFrameLayout021_def] >> conj_tac
 >- (gen_tac >>
     mp_tac (ISPEC “p:word64” (prove(“!p:word64. (65536w <=+ p \/ (360w <=+ p /\ p <+ 368w)) ==>
               40w <=+ p - 3864w”,blastLib.BBLAST_TAC))) >>
     simp [WORD_LS,WORD_LO]) >>
 gen_tac >> strip_tac >>
 `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7` by decide_tac >>
 gvs [] >> EVAL_TAC);
