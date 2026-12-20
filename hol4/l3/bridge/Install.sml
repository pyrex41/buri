val bridge_store_outside = prove(
 “!a p put m v. 8 <= w2n (p - a) ==> storeLE021 put m a v p = m p”,
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val call_mem_keep = prove(
 “!ex regs put m y p.
    helperLayout021 ex (regs 8) (regs 9) (regs 2) /\ helperLive021 ex (regs 8) p ==>
    callMem021 put m regs y p = m p”,
 rpt gen_tac >> rewrite_tac [helperLayout021_def] >> strip_tac >>
 qpat_x_assum `!p. _` (mp_tac o Q.SPEC `p`) >>
 simp [] >> strip_tac >>
 simp [callMem021_def,transferMem021_def,bridge_store_outside]);

val install_entry = prove(
 “!image m ex regs st. helperImage021 image m ex /\
    helperLayout021 ex (regs 8) (regs 10) (regs 2) /\
    bareStateL3021 m regs 0x1da40w st ==> prologueEntry021 m ex regs st”,
 rewrite_tac [helperImage021_def,helperLayout021_def,helperLive021_def,prologueEntry021_def] >>
 rpt strip_tac >> res_tac >> fs []);

val helper_install = solve "helper_install"
 (rpt gen_tac >> rewrite_tac [bridgeEntry021_def] >> strip_tac >>
  drule_all checked_call_sp >> strip_tac >>
  drule_all checked_overflow_call >> simp [LET_THM,GSYM callMem021_def] >> strip_tac >>
  `r 2 = regs 2 /\ r 8 = regs 8 /\ r 9 = regs 9 /\ r 10 = regs 9 /\ r 1 = 0x661a0w /\
   r 11 = (if sub then 1w else 0w) /\ r 18 = entry_pc021 sub + 254w /\ r 19 = regs 19`
    by gvs [bareStateL3021_def] >>
  `helperImage021 image (callMem021 SOME m regs y) ex` by
    (match_mp_tac image_keep >> qexists_tac `m` >> qexists_tac `regs 8` >> rpt strip_tac >>
     TRY (first_assum ACCEPT_TAC) >> match_mp_tac call_mem_keep >> qexists_tac `ex` >> simp []) >>
  simp [] >> conj_tac >-
    (qexists_tac `r` >> simp [] >> match_mp_tac install_entry >>
     qexists_tac `image` >> simp []) >>
  rpt strip_tac >> match_mp_tac call_mem_keep >> qexists_tac `ex` >> simp []);
