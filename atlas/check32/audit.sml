open Atlas28Theory AtlasCheckTheory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect name =
   let val th=DB.fetch "AtlasCheck" name
   in ensure (null (hyp th) andalso null (free_vars (concl th)) andalso
      (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 val _=ensure (null (DB.axioms "AtlasCheck")) "unexpected axioms"
 fun exact (name,t) = ensure (aconv (concl (inspect name)) t) name
 val _=app exact [
 ("verifier_equivalence", “∀p s r d. allocationWF p ⇒ (specCheck p s r d ⇔ ∃ws. verify32 p s r d ws)”),
 ("clocked_equivalence", “∀p s r d. allocationWF p ⇒ (specCheck p s r d ⇔ ∃ws n. checkExec p s r d ws n)”),
 ("automatic_sound", “∀p s r d. allocationWF p ∧ auto32 p s r d ⇒ specCheck p s r d”),
 ("automatic_complete", “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒ auto32 p s r d”)]
 fun report name = (print ("BEGIN "^name^"\n");print_thm (inspect name);print ("\nPASS "^name^"\n"))
 val _=app report ["walk_simulation","recover_tape","automatic_sound","automatic_complete",
 "structural_equivalence","arbitrary_graph_alignment","check_characterization",
 "clocked_check_sound","clocked_check_complete","clocked_equivalence",
 "row_replay","rows_replay","verifier_exact","verifier_equivalence",
 "verifier_closedBound","driver_has_witness"]
 in print "PASS AtlasCheck\n" end;
