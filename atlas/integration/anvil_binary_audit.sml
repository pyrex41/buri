load "AnvilBinaryVerifyTheory";
open HolKernel Parse boolLib bossLib wordsTheory listTheory optionTheory
     buriA64Theory AnvilBinaryVerifyTheory;

val _ = let
  val theories = ["AnvilBinaryVerify", "buriA64"]
  val _ = List.app (fn t => load (t ^ "Theory")) theories
  val _ = List.app (fn thy =>
    if null (DB.axioms thy) then ()
    else raise Fail ("unexpected axioms in " ^ thy)) theories

  fun check nm =
    let
      val th = DB.fetch "AnvilBinaryVerify" nm
      val ok = null (hyp th) andalso null (free_vars (concl th))
               andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
    in
      if ok then print ("PASS " ^ nm ^ "\n")
      else raise Fail ("anvil binary audit failed: " ^ nm)
    end
  val _ = List.app check
    ["factor_fold_bin_all_decode",
     "factor_fold_bin_decoded",
     "factor_fold_bin_exec_ok",
     "factor_fold_bin_exec_overflow_traps"]
in
  print "ANVIL_BINARY_VERIFY_OK\n"
end;
