val call_readback = prove(
 “!m regs y. runOperands021 (callMem021 SOME m regs y)
     (regs 9) (regs 19) (regs 8) (regs 18) y”,
 simp [runOperands021_def,callMem021_def,transferMem021_def,
       EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 rpt conj_tac >> blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);

val count_outside_prefix = prove(
 “!p vm m. w2n (p - vm) < 72 ==>
   publish32_021 SOME m (vm + 968w) 2w p = m p”,
 rw [publish32_021_def,combinTheory.UPDATE_def] >> gvs []);

val bridge_operands = solve "bridge_operands"
 (rpt gen_tac >> strip_tac >>
  match_mp_tac operands_stable >> qexists_tac `callMem021 SOME m regs y` >>
  rewrite_tac [call_readback,bridgeMem021_def] >>
  rpt strip_tac >>
  `stackLive021 ex (regs 9) (regs 8) p`
    by (rewrite_tac [stackLive021_def] >> decide_tac) >>
  qpat_x_assum `helperLayout021 _ _ _ _` (strip_assume_tac o REWRITE_RULE [helperLayout021_def]) >> metis_tac [stack_live,count_outside_prefix]);
