val _ = solve "vm_root_realloc_call"
 (rpt gen_tac >> rewrite_tac [vmRootReallocEntry021_def] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`regs`,`st`] vm_root_scale) >> ASM_REWRITE_TAC [] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(11 =+ (regs 9 << 3)) regs`,`Next st`] vm_root_hi) >>
  ASM_REWRITE_TAC [combinTheory.UPDATE_APPLY] >> strip_tac >>
  mp_tac (Q.SPECL [`m`,`ex`,`(1 =+ 0x4e0f4w) ((11 =+ (regs 9 << 3)) regs)`,`Next (Next st)`] vm_root_realloc) >>
  ASM_REWRITE_TAC [combinTheory.UPDATE_APPLY] >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“3”,“2”,“1”]) >>
  gvs [LET_THM,bareStateL3021_def,hostFrameL3021_def,combinTheory.UPDATE_APPLY,combinTheory.UPDATE_def]);
