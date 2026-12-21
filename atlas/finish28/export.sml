val exports28=[
 ("check_implies_closedBound",sound28),
 ("public_allocationWF",publicWF28),
 ("public_certificate_issuance",public28),
 ("raw_counterexample",witness28),
 ("raw_incompatible_with_sound_check",refute28),
 ("raw_issuance_false",rawFalse28),
 ("raw_structural_issuance",rawTotal28),
 ("allocation_alignment",align28),
 ("unconditional_certificate_issuance",issue28)];
fun save28 (n,t)=
 if null(hyp t) andalso null(free_vars(concl t)) andalso
   (Tag.isDisk(Thm.tag t) orelse Tag.isEmpty(Thm.tag t))
 then ignore(save_thm(n,t)) else raise Fail ("unclean theorem "^n);
val _=app save28 exports28;
val _=export_theory();
