val exports30=[
 ("futamura_first",first30),
 ("all_programs_first",projection30),
 ("public_first",public30),
 ("interpreter_admissibility",admission30),
 ("specialization_exact",exact30),
 ("residual_well_formed",rows30),
 ("unary_entry",GEN_ALL unary30),
 ("residual_disjoint",mismatch30),
 ("source_target_false",raw30),
 ("path_public",pathPublic),
 ("path_interpreter_correct",pathCorrect),
 ("pure_interpreter_transfer",semantics30),
 ("path_compilation_correct",pathResidual)];
fun save30 (n,t)=
 if null(hyp t) andalso null(free_vars(concl t)) andalso
   (Tag.isDisk(Thm.tag t) orelse Tag.isEmpty(Thm.tag t))
 then ignore(save_thm(n,t)) else raise Fail ("unclean theorem "^n);
val _=app save30 exports30;
val _=export_theory();
