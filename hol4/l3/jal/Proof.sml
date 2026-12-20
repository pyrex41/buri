
val _ = solve "jal_execution"
 (Cases >> rpt gen_tac >> strip_tac >>
  fs (entry_pc021_def :: jumpRewrite true @ jumpRewrite false) >>
  simp [jalExecL3021_def, EVAL “Decode 0x98d2806fw”, EVAL “Decode 0xa5c2806fw”,
        jalL3021_def, jalPostL3021_def, dfn'JAL_def, LET_THM,
        branchTo_def, write'GPR_def, write'NextFetch_def,
        EVAL “jalZero021 0x13d836w 0x98d2806fw”,
        EVAL “jalZero021 0x13df66w 0xa5c2806fw”] >>
  fs [NextFetch_def, PC_def, GPR_def, gpr_def, combinTheory.UPDATE_def]);
