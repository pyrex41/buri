val raise_keep = prove(
 “!base p put m x.
   40 <= w2n (p - base) ==>
   storeLE021 put m (base + 32w) x p = m p /\
   storeLE021 put m (base + 24w) x p = m p /\
   storeLE021 put m (base + 16w) x p = m p /\
   storeLE021 put m (base + 8w) x p = m p /\
   storeLE021 put m base x p = m p”,
 rpt gen_tac >> strip_tac >> rpt conj_tac >>
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);
val raise_keep_sp = SIMP_RULE (srw_ss()) []
 (Q.GEN `sp` (Q.SPEC `sp + 8w` raise_keep));
val raise_align = prove(
 “!sp:word64.
  7w && (sp + 40w) = 7w && sp /\ 7w && (sp + 32w) = 7w && sp /\
  7w && (sp + 24w) = 7w && sp /\ 7w && (sp + 16w) = 7w && sp /\
  7w && (sp + 8w) = 7w && sp”,
 gen_tac >> rpt conj_tac >> blastLib.BBLAST_TAC);
val raise_code_keep = prove(
 “!m ex m'. raiseFrameCode021 m ex /\ (!p. ex p ==> m' p = m p) ==>
    raiseFrameCode021 m' ex”,
 simp [raiseFrameCode021_def,raiseFrameBytes021_def] >> rpt gen_tac >> strip_tac >> simp []);
