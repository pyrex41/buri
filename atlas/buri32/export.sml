val exportsB=[
 ("tape_roundtrip",decode),("raw_verdict",rawVerdict),("raw_execution",rawRun),
 ("buri_specCheck",direct),("buri_closedBound",directBound),
 ("wire_equality",klEq),("call_two",callB),("literal_correct",litOK),
 ("silent_path_run",donePath),("covers_targets",coverOK),
 ("replay_inversion",rowsBridge),("loop_correct",loopOK),
 ("checker_cek",machine),("checker_run",operational),
 ("abi_inhabited",usable),("fixed_clock",exactB),("acceptance_prepared",noFail),
 ("witness_equivalence",witness),("specCheck_equivalence",equivalent),
 ("accepted_closedBound",sealed),("sufficient_clocks",enough),("online_acceptance",onlineB)];
val _=app (fn (name,t)=>let val th=GEN_ALL t in
 if null(hyp th) andalso null(free_vars(concl th)) andalso
 (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
 then ignore(save_thm(name,th)) else raise Fail name end) exportsB;
val _=export_theory();
