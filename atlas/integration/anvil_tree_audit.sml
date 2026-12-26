load "AnvilStepLib";
load "AnvilTreeTheory";
open HolKernel Parse boolLib bossLib AnvilTreeTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory optionTheory
  AnvilParseTheory AnvilBaseTheory AnvilStepLib;
val _ = let
  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"
  val th = DB.fetch "AnvilTree" "anvil_tree_fast_sum"
  val expected =
    “∀tr. ∃k_s k_r.
       treeRun k_s ^spec (kl_tree tr) = SOME (VDone [] (Normal (VNum (NInt (sum_tree tr))))) ∧
       treeRun k_r ^res (kl_tree tr) = treeRun k_s ^spec (kl_tree tr)”
  val _ = if clean_thm "AnvilTree" th expected
          then () else raise Fail "anvil tree theorem mismatch"
  val _ =
    if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
      let
        val certBytes = bytes "cert.kl"
        val hth = DB.fetch "AnvilTree" "anvil_tree_hops_ok"
        val hexp =
          “∃d_s d_r.
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "fast-sum") = SOME d_s ∧
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "fast-sum") = SOME d_r ∧
             parseTargetHops "fast-sum" ^certBytes = SOME [(d_s, d_r)]”
      in
        if clean_thm "AnvilTree" hth hexp
        then () else raise Fail "anvil tree hops theorem mismatch"
      end
    else ()
in
  print_thm th;
  print "\nPASS anvil_tree_fast_sum\n"
end;
