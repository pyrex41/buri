open Atlas28Theory AtlasCheckTheory AtlasShenTheory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect name =
   let val th=DB.fetch "AtlasShen" name
   in ensure (null (hyp th) andalso null (free_vars (concl th)) andalso
      (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 val _=ensure (null (DB.axioms "AtlasShen")) "unexpected axioms"
 fun exact (name,t) = ensure (aconv (concl (inspect name)) t) name
 val _=app exact [
 ("raw_verify_equivalence", “∀p s r d w. specWF p ⇒
   (sc_verify p s r d w ⇔ ∃ws. w=tasks ws ∧ verify32 p s r d ws)”),
 ("execution_correspondence", “∀p s r d w. specWF p ⇒ ∃b. ∀n. b≤n ⇒
   (exec_verify n p s r d w ⇔ ∃ws. w=tasks ws ∧ verify32 p s r d ws)”),
 ("execution_specCheck", “∀p s r d. allocationWF p ⇒
   (specCheck p s r d ⇔ ∃w n. exec_verify n p s r d w)”),
 ("execution_closedBound", “∀p s r d w n. allocationWF p ∧ exec_verify n p s r d w ⇒
   let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”),
 ("driver_acceptance", “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒
   ∃w b. ∀n. b≤n ⇒ exec_verify n p s r d w”)]
 fun report name = (print ("BEGIN "^name^"\n");print_thm (inspect name);print ("\nPASS "^name^"\n"))
 val _=app report ["pattern_equivalence","parameters_equivalence","source_key_equivalence",
 "history_equivalence","path_equivalence","edges_equivalence","distinct_equivalence",
 "wire_inversion","rows_equivalence","verify_equivalence","raw_verify_equivalence",
 "spec_equivalence","finite_row_calls","finite_sound","eventual_acceptance",
 "execution_correspondence","execution_specCheck","execution_closedBound","driver_acceptance"]
 in print "PASS AtlasShen\n" end;
