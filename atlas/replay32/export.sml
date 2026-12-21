val exportsR=[
 ("native_signatures",signaturesN),("native_install",installN),("native_edges_body",actualEdges),
 ("curried_call",nativeCall),("native_edges_execution",edgeCall),
 ("fragment_simulation",simulate),("driver_supported",allSafe),("lookup_compiled",linked),
 ("selector_execution",selOK),("collector_execution",colOK),("coverage_execution",coverage),
 ("rows_execution",generated),("admission_equivalence",admission),("tape_equivalence",goalR),
 ("verifier_execution",verifyR),("raw_execution_replay",fullR),("fuel_threshold",runProof),
 ("witness_acceptance",iffR),("replay_specCheck",rawExact),("replay_closedBound",sealR),
 ("online_replay",autoR),("decode_online",decodeR),("source_specCheck",sourceR)];
val _=app (fn (name,t)=>let val th=GEN_ALL t in
 if null(hyp th) andalso null(free_vars(concl th)) andalso
 (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
 then ignore(save_thm(name,th)) else raise Fail name end) exportsR;
val _=print "EXPORTING\n"; val _=export_theory();
