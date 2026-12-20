val integer_code = solve "integer_code"
 (rpt gen_tac >>
  simp [helperImage021_def,integerSites021_def,EVERY_APPEND,
        runTagsCode021_def,runOpClassCode021_def,runIntegerBranchCode021_def,
        EVERY_MEM,pairTheory.FORALL_PROD] >> metis_tac []);
