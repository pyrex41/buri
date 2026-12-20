val growth_step = prove(
 #2 (valOf (List.find (fn (n,_) => n = "vm_root_growth_step") goals)),
 rpt gen_tac >> strip_tac >>
 drule_all growth_mv >> strip_tac >>
 drule_all growth_slli >> strip_tac >>
 drule_all growth_bltu >> strip_tac >>
 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
 Cases_on `regs 14 <+ regs 12` >>
 gvs [LET_THM,hostFrameL3021_def,bareStateL3021_def,
      combinTheory.UPDATE_def,combinTheory.UPDATE_APPLY]);
val _ = solve "vm_root_growth_step" (ACCEPT_TAC growth_step);
