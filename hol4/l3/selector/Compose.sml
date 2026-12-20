val select_pair = prove(
 “!m ex regs st. selectorCode021 m ex /\ bareStateL3021 m regs 0x1da46w st ==>
   bareStateL3021 m ((8 =+ regs 10) ((12 =+ 148w) regs))
     (if w2n (regs 11) < 149 then 0x1da50w else 0x1da62w)
     (Next (Next (Next st))) /\ hostFrameL3021 st (Next (Next (Next st)))”,
 rpt gen_tac >> strip_tac >>
 drule_all selector_limit >> strip_tac >>
 drule_all selector_vm >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 drule_all selector_branch >>
 Cases_on `w2n (regs 11) < 149` >>
 fs [combinTheory.UPDATE_APPLY,WORD_LO,hostFrameL3021_def] >>
 `(148 < w2n (regs 11)) = ~(w2n (regs 11) < 149)` by decide_tac >>
 simp []);

val _ = solve "selector_oob"
 (rpt gen_tac >> strip_tac >>
 `~(w2n (regs 11) < 149)` by decide_tac >>
 drule_all select_pair >> simp [] >> strip_tac >>
 drule_all selector_zero >> strip_tac >>
 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
 gvs [LET_THM,bareStateL3021_def,hostFrameL3021_def,selectorRegs021_def,combinTheory.UPDATE_def] >>
 rw [] >> gvs []);

val _ = solve "selector_lookup"
 (rpt gen_tac >> strip_tac >>
 drule_all select_pair >> simp [] >> strip_tac >>
 drule_all selector_shift >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 drule_all selector_auipc >> strip_tac >>
 drule_all selector_addi >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 drule_all selector_add >> simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 qpat_assum `bareStateL3021 _ _ 0x1da5ew _` (fn th =>
   case snd (strip_comb (concl th)) of
     [m,r,_,s] => mp_tac (SPECL [m,“ex:word64 -> bool”,r,s,
                                “(regs:num -> word64) 11”,“raw:word32”] selector_lw)
   | _ => raise Fail "unexpected bareStateL3021 application") >>
 simp [combinTheory.UPDATE_APPLY] >> strip_tac >>
 drule_all selector_jump >> strip_tac >>
 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“9”,“8”,“7”,“6”,“5”,“4”,“3”,“2”,“1”]) >>
 gvs [LET_THM,bareStateL3021_def,hostFrameL3021_def,selectorRegs021_def,combinTheory.UPDATE_def] >>
 rw [] >> gvs []);
