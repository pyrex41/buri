load "stringSyntax";
load "AnvilFutamuraTheory";
open HolKernel Parse boolLib bossLib AnvilFutamuraTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory optionTheory AnvilParseTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"
  fun clean_thm t exp =
    aconv (concl t) exp andalso null (hyp t) andalso null (free_vars (concl t))
    andalso (Tag.isDisk (Thm.tag t) orelse Tag.isEmpty (Thm.tag t))
    andalso null (DB.axioms "AnvilFutamura") andalso null (DB.axioms "AnvilParse")
    andalso null (DB.axioms "buriKLExamples")
  val fp_th = DB.fetch "AnvilFutamura" "anvil_futamura_fast_pipeline"
  val fp_exp =
    “∀x. ∃k_s k_r.
       futRun "fast-pipeline" k_s ^spec (VNum (NInt x)) =
         SOME (VDone [] (Normal (VNum (NInt (x + 5))))) ∧
       futRun "fast-pipeline" k_r ^res (VNum (NInt x)) =
         futRun "fast-pipeline" k_s ^spec (VNum (NInt x))”
  val _ = if clean_thm fp_th fp_exp then () else raise Fail "anvil futamura theorem mismatch (fast-pipeline)"
  val rl_th = DB.fetch "AnvilFutamura" "anvil_futamura_run_loop"
  val rl_exp =
    “∀n. ∃k_s k_r.
       futRun "run-loop" k_s ^spec (VNum (NInt (&n))) =
         SOME (VDone [] (Normal (VNum (NInt (12 + 3 * &n))))) ∧
       futRun "run-loop" k_r ^res (VNum (NInt (&n))) =
         futRun "run-loop" k_s ^spec (VNum (NInt (&n)))”
  val _ = if clean_thm rl_th rl_exp then () else raise Fail "anvil futamura theorem mismatch (run-loop)"
  val _ =
    if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
      let
        val certBytes = bytes "cert.kl"
        val hth = DB.fetch "AnvilFutamura" "anvil_futamura_hops_ok"
        val hexp =
          “∃fp_s fp_r rl_s rl_r.
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "fast-pipeline") = SOME fp_s ∧
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "fast-pipeline") = SOME fp_r ∧
             parseTargetHops "fast-pipeline" ^certBytes = SOME [(fp_s, fp_r)] ∧
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "run-loop") = SOME rl_s ∧
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "run-loop") = SOME rl_r ∧
             parseTargetHops "run-loop" ^certBytes = SOME [(rl_s, rl_r)]”
      in
        if clean_thm hth hexp then () else raise Fail "anvil futamura hops theorem mismatch"
      end
    else ()
in
  print_thm fp_th;
  print "\nPASS anvil_futamura_fast_pipeline\n";
  print_thm rl_th;
  print "\nPASS anvil_futamura_run_loop\n"
end;
