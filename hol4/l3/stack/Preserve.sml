val stack_outside = prove(
 “!a p put m x. 16 <= w2n (p - a) ==>
    storeLE021 put m (a + 8w) x p = m p /\ storeLE021 put m a x p = m p”,
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val stack_keep = prove(
 “!sp ex vm fp p put m x. stackLayout021 ex vm fp sp /\ stackLive021 ex vm fp p ==>
    storeLE021 put m ((sp - 16w) + 8w) x p = m p /\
    storeLE021 put m (sp - 16w) x p = m p”,
 rewrite_tac [stackLayout021_def] >> rpt strip_tac >> metis_tac [stack_outside]);

val stack_code_keep = prove(
 “!sp ex vm fp m x. stackLayout021 ex vm fp sp /\ stackCode021 m ex ==>
   stackCode021 (storeLE021 SOME m ((sp - 16w) + 8w) x) ex”,
 rpt gen_tac >> strip_tac >>
 ‘!p. ex p ==> storeLE021 SOME m ((sp - 16w) + 8w) x p = m p’ by
   (rpt strip_tac >> metis_tac [stack_keep,stackLive021_def]) >>
 fs [stackCode021_def,stackBytes021_def] >> metis_tac []);

val stack_read = prove(
 “!putm addr x y. epilogueFrame021
    (storeLE021 SOME (storeLE021 SOME putm (addr + 8w) y) addr x) addr x y”,
 simp [epilogueFrame021_def,EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);
