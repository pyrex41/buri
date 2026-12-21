val exports29=[
 ("universal_supercompiler_correctness",universal29),
 ("public_observational_preservation",public29),
 ("raw_correctness_false",raw29),
 ("checked_preservation",preservation29),
 ("entry_execution",execution29),
 ("residual_entry",residualEntry29),
 ("divergence_preserved",divergence29),
 ("bounded_prefix_clients",GEN_ALL prefixesBound),
 ("guarded_trace_bound",GEN_ALL guardedBoundT),
 ("execution_appends_events",GEN_ALL postEval)];
fun save29 (n,t)=
 if null(hyp t) andalso null(free_vars(concl t)) andalso
   (Tag.isDisk(Thm.tag t) orelse Tag.isEmpty(Thm.tag t))
 then ignore(save_thm(n,t)) else raise Fail ("unclean theorem "^n);
val _=app save29 exports29;
val _=export_theory();
