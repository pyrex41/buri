val root_sp_align = prove(
 “!sp:word64. sp && 15w = 0w ==> (sp - 32w) && 7w = 0w /\ (sp - 32w) && 15w = 0w”,
 gen_tac >> blastLib.BBLAST_TAC);
val _ = solve "vm_root_frame"
 (rpt gen_tac >> strip_tac >>
  drule_all root_adjust >> strip_tac >>
  `((2 =+ (regs 2 - 32w)) regs) 2 && 7w = 0w /\
   (!p. ex p ==> 32 <= w2n (p - ((2 =+ (regs 2 - 32w)) regs) 2))` by
    (mp_tac (Q.SPEC `regs 2` root_sp_align) >>
     fs [vmRootFrameLayout021_def,combinTheory.UPDATE_def]) >>
  MAP_EVERY (fn th => drule_all th >> strip_tac) (rootStores @ [root_mv]) >>
  assume_tac (Q.SPECL [`m`,`regs`] root_readbacks) >>
  mp_tac (Q.SPEC `regs 2` root_sp_align) >>
  rewrite_tac (FUNPOW_SUC :: CONJUNCT1 FUNPOW ::
    map (numLib.num_CONV o numSyntax.term_of_int) (List.tabulate(6,fn i => i+1))) >>
  fs [LET_THM,hostFrameL3021_def,vmRootFrameBase021_def,vmRootFrameLayout021_def,
      vmRootFrameMem021_def,combinTheory.UPDATE_def] >> rpt strip_tac >> fs []);
