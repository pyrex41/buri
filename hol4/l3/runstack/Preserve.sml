(* The seven slots occupy [base+120,base+176) modulo 2^64. *)
val run_keep = prove(
 “!base p put m x.
    176 <= w2n (p - base) ==>
    storeLE021 put m (base + 168w) x p = m p /\
    storeLE021 put m (base + 160w) x p = m p /\
    storeLE021 put m (base + 152w) x p = m p /\
    storeLE021 put m (base + 144w) x p = m p /\
    storeLE021 put m (base + 136w) x p = m p /\
    storeLE021 put m (base + 128w) x p = m p /\
    storeLE021 put m (base + 120w) x p = m p”,
 rpt gen_tac >> strip_tac >> rpt conj_tac >> rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val run_code = prove(
 “!m ex m'. runStackCode021 m ex /\ (!p. ex p ==> m' p = m p) ==>
     runStackCode021 m' ex”,
 simp [runStackCode021_def,runStackBytes021_def] >> rpt gen_tac >> strip_tac >> simp []);

val run_align = prove(
 “!sp:word64.
   7w && (sp - 176w) = 7w && sp /\ 15w && (sp - 176w) = 15w && sp /\
   7w && (sp + 168w) = 7w && sp /\ 7w && (sp + 160w) = 7w && sp /\
   7w && (sp + 152w) = 7w && sp /\ 7w && (sp + 144w) = 7w && sp /\
   7w && (sp + 136w) = 7w && sp /\ 7w && (sp + 128w) = 7w && sp /\
   7w && (sp + 120w) = 7w && sp”,gen_tac >> rpt conj_tac >> blastLib.BBLAST_TAC);
