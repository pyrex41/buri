val resultsSh=[
 ("pattern_equivalence",patternSh),("parameters_equivalence",patsSh),
 ("source_key_equivalence",GEN_ALL legalSh),("history_equivalence",GEN_ALL historySh),
 ("path_equivalence",pathSh),("edges_equivalence",GEN_ALL edgeSh),
 ("distinct_equivalence",distinctSh),("wire_inversion",wireInv),
 ("rows_equivalence",GEN_ALL rowsSh),("verify_equivalence",checkSh),
 ("raw_verify_equivalence",rawSh),("spec_equivalence",exactSh),
 ("finite_row_calls",GEN_ALL finiteSh),("finite_sound",finiteSafe),
 ("eventual_acceptance",eventualSh),("execution_correspondence",convergenceSh),
 ("execution_specCheck",runtimeSh),("execution_closedBound",runtimeSound),
 ("driver_acceptance",runtimeDriver)];
val _=app (fn (name,th)=>if null(hyp th) andalso null(free_vars(concl th)) andalso
 (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
 then ignore(save_thm(name,th)) else raise Fail name) resultsSh;
val _=export_theory();
