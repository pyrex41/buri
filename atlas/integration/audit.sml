load "stringSyntax";
load "AtlasAffineTheory";
open HolKernel Parse boolLib bossLib AtlasAffineTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "input.atlas"
  val dst = bytes "program.kl"
  val th = DB.fetch "AtlasAffine" "generated_program"
  val expected = “∀x. (case sourceRun ^src x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
      targetRun ^dst x = sourceRun ^src x”
  val _ = if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
             andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
             andalso null (DB.axioms "AtlasAffine") andalso null (DB.axioms "buriKLExamples")
          then () else raise Fail "generated program theorem mismatch"
in print_thm th; print "\nPASS generated_program\n" end;
