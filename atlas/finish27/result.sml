val kernel27=prove(target,complete27);
fun clean27 th =
 (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) andalso null (hyp th)
 andalso null (free_vars (concl th)) andalso aconv (concl th) target;
val _=if clean27 kernel27 then () else raise Fail "target 27 mismatch or untrusted inference";
val _=save_thm("generatedFacts27",GEN_ALL generatedFacts27);
val _=save_thm("worklist_produces_closed_graph",kernel27);
(* Discharge the run premise on the public domain, retaining uniqueness. *)
val total27=prove(
 “∀src p s. publicO src=SOME p ⇒ ∃r d.
   (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧
   alignedRowsO p r d ∧
   (let k=linkO p r d in closedBound k.srcH k.dstH (netH k) ∧
     specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)”,
 rpt gen_tac >> strip_tac >> mp_tac (Q.INST [‘src’|->‘src’,‘p’|->‘p’,‘s’|->‘s’] publicRunsO) >>
 simp [] >> strip_tac >> qexistsl_tac [‘r’,‘d’] >>
 mp_tac (Q.SPECL [‘src’,‘p’,‘s’,‘r’,‘d’] kernel27) >> simp []);
val _=save_thm("public_total_graph",total27);
val _=export_theory();
