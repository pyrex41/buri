load "stringSyntax";
load "AnvilFactorTheory";
open HolKernel Parse boolLib bossLib AnvilFactorTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"
  val th = DB.fetch "AnvilFactor" "anvil_factor_fold"
  val expected = “∀x. (case factorRun ^spec x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
      factorRun ^res x = factorRun ^spec x”
  val _ = if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
             andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
             andalso null (DB.axioms "AnvilFactor") andalso null (DB.axioms "buriKLExamples")
          then () else raise Fail "anvil factor theorem mismatch"
in print_thm th; print "\nPASS anvil_factor_fold\n" end;
