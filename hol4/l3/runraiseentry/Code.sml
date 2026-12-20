val raise_code = solve "raise_code"
 (rpt gen_tac >>
  simp [helperImage021_def,raiseSites021_def,EVERY_APPEND,
        runExitSetupCode_def,runExitCallCode021_def,EVERY_MEM,pairTheory.FORALL_PROD] >>
  metis_tac []);
