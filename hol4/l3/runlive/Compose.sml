val keep_install = prove(
 “!image table m m' ex vm fp sp.
   helperImage021 image m ex /\ runTable021 table m /\ runLimitCode021 m ex /\
   (!p. runStackLive021 ex vm fp sp p ==> m' p = m p) ==>
   helperImage021 image m' ex /\ runTable021 table m' /\ runLimitCode021 m' ex”,
 rpt gen_tac >> strip_tac >>
 `!p. helperLive021 ex fp p ==> m' p = m p`
   by metis_tac [runStackLive021_def,stackLive021_def,helperLive021_def] >>
 conj_tac >- metis_tac [image_keep] >>
 `!p. ex p ==> m' p = m p` by metis_tac [helperLive021_def] >>
 conj_tac >- (fs [runTable021_def,runStackLive021_def] >> metis_tac []) >>
 fs [runLimitCode021_def]);

val run_frame = solve "run_frame"
 (rpt gen_tac >> strip_tac >>
  drule_all table_live >> simp [LET_THM] >> strip_tac >>
  fs [runLiveEntry021_def] >>
  drule_all checked_overflow_run >> simp [LET_THM] >> strip_tac >>
  `r 1 = 0x1da72w /\ r 2 = regs 2 - 16w /\ r 8 = regs 9 /\
   r 9 = regs 9 /\ r 10 = regs 9 /\ r 11 = (if sub then 1w else 0w) /\
   r 18 = entry_pc021 sub + 254w /\ r 19 = regs 19`
     by gvs [bareStateL3021_def] >>
  `runStackLayout021 ex (r 10) (regs 8) (r 2)` by simp [] >>
  drule_all checked_run_stack >> simp [LET_THM] >> strip_tac >>
  `!p. runStackLive021 ex (regs 9) (regs 8) (regs 2 - 16w) p ==>
        runStackMem021 SOME (bridgeMem021 SOME m regs y) r p = bridgeMem021 SOME m regs y p`
     by simp [] >>
  drule_all keep_install >> strip_tac >>
  drule_all checked_run_limit >> strip_tac >>
  rewrite_tac [GSYM (EVAL “9 + 49”),FUNPOW_ADD,numLib.num_CONV “9”,FUNPOW_SUC] >>
  rpt conj_tac >> TRY (qexists_tac `r`) >>
  fs [hostFrameL3021_def] >> gvs [bareStateL3021_def,combinTheory.UPDATE_APPLY]);
