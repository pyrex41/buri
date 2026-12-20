val clear_outside = prove(
 “!a p m. 4 <= w2n (p - a) ==> clear32_021 SOME m a p = m p”,
 rw [clear32_021_def,combinTheory.UPDATE_def] >> gvs []);

val clear_preserves = prove(
 “!m ex sp saved ret a.
    epilogueCode021 m ex /\ epilogueFrame021 m sp saved ret /\ epilogueLayout021 sp a ==>
    epilogueCode021 (clear32_021 SOME m a) ex /\
    epilogueFrame021 (clear32_021 SOME m a) sp saved ret”,
 rpt gen_tac >> simp [epilogueCode021_def,epilogueFrame021_def,
                      epilogueLayout021_def,epilogueBytes021_def] >>
 strip_tac >> simp [clear_outside,EVAL “readLE021 8 m a”] >>
 fs [EVAL “readLE021 8 m a”]);

val _ = solve "primitive_return"
 (rpt gen_tac >> strip_tac >>
  drule_all clear_preserves >> strip_tac >>
  `regs 2 && 7w = 0w /\ (regs 8 + 968w) && 7w = 0w` by fs [epilogueLayout021_def] >>
  drule_all clear_count >> strip_tac >>
  drule_all restore_frame >> simp [LET_THM] >> strip_tac >>
  rewrite_tac [GSYM (EVAL “4 + 1”),FUNPOW_ADD,numLib.num_CONV “1”,FUNPOW_SUC] >>
  gvs [hostFrameL3021_def,bareStateL3021_def,combinTheory.UPDATE_def]);
