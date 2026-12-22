load "stringSyntax";
load "AtlasFamilyTheory";
open AtlasFamilyTheory buriObservationTheory integerTheory;
open AtlasArgumentsTheory buriKLValueTheory;
open HolKernel Parse boolLib bossLib AtlasRowsTheory AtlasProgramTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn ("artifact/" ^ path)
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "input.atlas"
  val ir = bytes "program.ir"
  val cert = bytes "program.cert"
  val dst = bytes "program.kl"
  fun exact name expected =
    let val th = DB.fetch "AtlasFamily" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail ("family theorem mismatch " ^ name)
    end
  val _ = if null (DB.axioms "AtlasFamily") then () else raise Fail "AtlasFamily axioms"

  val _ = exact "affine_family" “∀src ir cert dst a b.
    affineShape src ir cert a b ∧ validatesRows ir cert dst ⇒
    ∀x. interpretSpec src x = SOME (VDone [] (Normal (VNum (NInt (a*x+b))))) ∧
        invokeRows (wireDefs dst) x = interpretSpec src x”
  val _ = exact "affine_witness" “affineShape ^src ^ir ^cert 3 2 ∧ validatesRows ^ir ^cert ^dst”
  val _ = prove (“¬affineShape ^src ^ir ^cert 3 9”, REWRITE_TAC [affineShape_def] >> EVAL_TAC >> simp [])
in print "PASS family audit\n" end;
