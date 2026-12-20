val bytes_keep = prove(
 “!m m' ex bytes.
   EVERY (λ(p,b). m p = SOME b /\ ex p) bytes /\
   (!p. ex p ==> m' p = m p) ==>
   EVERY (λ(p,b). m' p = SOME b /\ ex p) bytes”,
 simp [EVERY_MEM] >> rpt gen_tac >> strip_tac >>
 Cases >> simp [] >> strip_tac >> qpat_x_assum `!x. MEM x _ ==> _` (qspec_then `(q,r)` mp_tac) >> simp [] >> strip_tac >> simp []);

val frame_keeps_code = prove(
 “!m ex r m'.
   raiseFrameLayout021 ex (r 10) (r 2) /\
   (!p. ~raiseFrameWriteAddr021 (r 2) p ==> m' p = m p) /\
   raiseQuietCode021 m ex /\ raiseRootCode021 m ex ==>
   raiseQuietCode021 m' ex /\ raiseRootCode021 m' ex”,
 rpt gen_tac >> strip_tac >>
 `!p. ex p ==> m' p = m p` by
   (fs [raiseFrameLayout021_def,raiseFrameWriteAddr021_def,NOT_LESS] >> metis_tac []) >>
 fs [raiseQuietCode021_def,raiseRootCode021_def] >> metis_tac [bytes_keep]);

local
 val mem = “raiseFrameMem021 SOME m r”
 val regs = “(10 =+ 0w) ((18 =+ r 11) ((9 =+ r 13) ((8 =+ r 10)
               ((2 =+ raiseFrameBase021 (r 2)) (r:num -> word64)))))”
 val frame = “FUNPOW Next 10 st”
 val quiet = “FUNPOW Next 1 ^frame”
in
val _ = solve "raise_empty_call"
 (rpt gen_tac >> strip_tac >>
  drule_all checked_raise_frame >> simp [LET_THM] >> strip_tac >>
  drule_all frame_keeps_code >> strip_tac >>
  mp_tac (SPECL [mem,“ex:word64 -> bool”,regs,frame,“(r:num -> word64) 10”] checked_raise_quiet_empty) >>
  impl_tac >- fs [combinTheory.UPDATE_def] >>
  simp [LET_THM] >> strip_tac >>
  mp_tac (SPECL [mem,“ex:word64 -> bool”,regs,quiet,“(r:num -> word64) 10”,“(r:num -> word64) 12”] checked_raise_root) >>
  impl_tac >- fs [combinTheory.UPDATE_def] >>
  full_simp_tac pure_ss (FUNPOW_SUC :: CONJUNCT1 FUNPOW ::
    map (numLib.num_CONV o numSyntax.term_of_int) (List.tabulate(15,fn i => i+1))) >>
  fs [LET_THM,hostFrameL3021_def,raiseEmptyPostRegs021_def,combinTheory.UPDATE_def] >>
  strip_tac >> fs [bareStateL3021_def] >> rw [] >> gvs [])
end;
