val exportsU=[
 ("symbol_injective",inj),("encoded_equality",klEq),("driver_execution",simulate),
 ("driver_binding",linked),("call_arguments",firstArg),("user_dispatch",user),
 ("pattern_execution",patU),("patterns_execution",patsU),("key_execution",keyU),
 ("history_execution",histU),("path_execution",pathU),("coverage_execution",coverU),
 ("distinct_execution",distinctU),("fn_binding",fnU),("curried_adapter",bridge),
 ("native_selector",selectU),("native_collector",collectU),("rows_execution",rowU),
 ("map_execution",mapRun),("member_execution",memU),("length_execution",lenU),
 ("not_execution",notU),("head_error",outHead),("trap_error",trapBad),
 ("bad_map_rejected",reject),("native_verify",verifyU),("verify_execution",execution),
 ("verify_threshold",threshold),("verify_witness",iffU),("native_specCheck",rawExact),
 ("native_closedBound",sealU),("native_online",autoU)];
val _=app (fn (name,t)=>let val th=GEN_ALL t in
 if null(hyp th) andalso null(free_vars(concl th)) andalso
 (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
 then ignore(save_thm(name,th)) else raise Fail name end) exportsU;
val _=export_theory();
