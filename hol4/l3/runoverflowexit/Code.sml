val exit_code = solve "exit_code"
 (rpt gen_tac >>
  simp [helperImage021_def,exitSites021_def,EVERY_APPEND,
        runUntagCode021_def,runOpRouteCode021_def,runOpCalcCode021_def,runRangeCode021_def,
        EVERY_MEM,pairTheory.FORALL_PROD] >> metis_tac []);
