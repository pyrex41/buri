val root_same = prove(
 “!m a x. readLE021 8 (storeLE021 SOME m a x) a = SOME x”,
 simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);

fun root_skip (i,j) =
 let fun disp n = wordsSyntax.mk_word(Arbnum.fromInt n,Arbnum.fromInt 64)
     val a = disp i and b = disp j
 in prove(
 “!m base x. readLE021 8 (storeLE021 SOME m (base - ^a) x) (base - ^b) =
    readLE021 8 m (base - ^b)”,
 simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def]) end;

val root_skips = List.concat (map (fn i =>
  map (fn j => root_skip (i,j)) (List.filter (fn j => i > j) [8,16,24,32]))
 [16,24,32]);

val root_outside = SIMP_RULE (srw_ss()) []
  (Q.GEN `sp` (Q.SPEC `sp - 32w` root_keep));

val root_readbacks = prove(
 “!m r. (!p:word64 . ~vmRootFrameWrite021 (r 2) p ==>
        vmRootFrameMem021 SOME m r p = m p) /\
   readLE021 8 (vmRootFrameMem021 SOME m r) (vmRootFrameBase021 (r 2) + 24w) = SOME (r 1) /\
   readLE021 8 (vmRootFrameMem021 SOME m r) (vmRootFrameBase021 (r 2) + 16w) = SOME (r 8) /\
   readLE021 8 (vmRootFrameMem021 SOME m r) (vmRootFrameBase021 (r 2) + 8w) = SOME (r 9) /\
   readLE021 8 (vmRootFrameMem021 SOME m r) (vmRootFrameBase021 (r 2) + 0w) = SOME (r 18)”,
 rpt gen_tac >> conj_tac
 >- (simp [vmRootFrameWrite021_def,vmRootFrameMem021_def,LET_THM,NOT_LESS] >>
     rpt strip_tac >> fs [root_outside])
 >> simp ([vmRootFrameBase021_def,vmRootFrameMem021_def,LET_THM,root_same] @ map (SIMP_RULE (srw_ss()) []) root_skips));
