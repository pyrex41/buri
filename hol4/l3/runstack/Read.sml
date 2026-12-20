val run_same = prove(
 “!m a x. readLE021 8 (storeLE021 SOME m a x) a = SOME x”,
 simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);

fun run_skip (i,j) =
 let fun disp n = wordsSyntax.mk_word(Arbnum.fromInt n,Arbnum.fromInt 64)
     val a = disp i and b = disp j
 in prove(
 “!m base x. readLE021 8 (storeLE021 SOME m (base + ^a) x) (base + ^b) =
    readLE021 8 m (base + ^b)”,
 simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def]) end;

val run_skips = List.concat (map (fn i =>
  map (fn j => run_skip (i,j)) (List.filter (fn j => i < j) [128,136,144,152,160,168,176,184]))
 [120,128,136,144,152,160,168]);

val run_saved = prove(
 “!m regs. runStackSaved021 (runStackMem021 SOME m regs) (regs 2 - 176w) regs”,
 simp_tac bool_ss ([runStackSaved021_def,runStackMem021_def,LET_THM,run_same] @ run_skips));

val run_outer = prove(
 “!m regs fp ret. epilogueFrame021 m (regs 2) fp ret ==>
    epilogueFrame021 (runStackMem021 SOME m regs) (regs 2) fp ret”,
 simp ([epilogueFrame021_def,runStackMem021_def,LET_THM] @
       map (fn th => SIMP_RULE (srw_ss()) [] (Q.SPECL [`mem`,`sp - 176w`] th) |> GEN_ALL) run_skips));
val run_live = prove(
 “!ex vm fp m mem regs. runStackLayout021 ex vm fp (regs 2) ==>
    !p. runStackLive021 ex vm fp (regs 2) p ==>
      runStackMem021 SOME m regs p = m p /\ runStackMem021 I mem regs p = mem p”,
 simp_tac bool_ss [runStackLayout021_def,runStackMem021_def,LET_THM] >>
 rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
 `176 <= w2n (p - (regs 2 - 176w))` by metis_tac [] >>
 ASM_SIMP_TAC bool_ss [run_keep]);
