val _ = solve "run_reject"
 (rpt gen_tac >> strip_tac >>
 `~(w2n (regs 11) <= 148)` by decide_tac >>
 drule_all runSelector_branch >> simp [WORD_HS] >> strip_tac >>
 drule_all runSelector_jump >> strip_tac >>
 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“2”,“1”]) >>
 fs [LET_THM,hostFrameL3021_def]);

val _ = solve "run_lookup"
 (rpt gen_tac >> strip_tac >>
 `w2n (regs 11) <= 148` by decide_tac >>
 drule_all runSelector_branch >> simp [WORD_HS] >> strip_tac >>
 drule_all runSelector_shift >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 drule_all runSelector_auipc >> strip_tac >>
 drule_all runSelector_addi >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 drule_all runSelector_add >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 qpat_assum `bareStateL3021 _ _ 0x1daaaw _` (fn th =>
   case snd (strip_comb (concl th)) of
     [m,r,_,s] => mp_tac (SPECL [m,“ex:word64 -> bool”,r,s,
                                “(regs:num -> word64) 11”,“raw:word32”] runSelector_lw)
   | _ => raise Fail "unexpected bareStateL3021 application") >>
 simp [combinTheory.UPDATE_APPLY] >> strip_tac >>

 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“6”,“5”,“4”,“3”,“2”,“1”]) >>
 gvs [LET_THM,bareStateL3021_def,hostFrameL3021_def,runSelectorRegs021_def,combinTheory.UPDATE_def] >>
 rw [] >> gvs []);
