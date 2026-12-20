val root_keep = prove(
 “!base p put m x.
   32 <= w2n (p - base) ==>
   storeLE021 put m (base + 24w) x p = m p /\
   storeLE021 put m (base + 16w) x p = m p /\
   storeLE021 put m (base + 8w) x p = m p /\
   storeLE021 put m base x p = m p”,
 rpt gen_tac >> strip_tac >> rpt conj_tac >>
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);
val root_align = prove(
 “!sp:word64.
  7w && (sp + 24w) = 7w && sp /\ 7w && (sp + 16w) = 7w && sp /\
  7w && (sp + 8w) = 7w && sp”,
 gen_tac >> rpt conj_tac >> blastLib.BBLAST_TAC);
val root_code_keep = prove(
 “!m ex m'. vmRootFrameCode021 m ex /\ (!p. ex p ==> m' p = m p) ==>
    vmRootFrameCode021 m' ex”,
 simp [vmRootFrameCode021_def,vmRootFrameBytes021_def] >> rpt gen_tac >> strip_tac >> simp []);
