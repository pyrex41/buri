load "stringSyntax";
load "AtlasProgramTheory";
open HolKernel Parse boolLib bossLib AtlasRowsTheory AtlasProgramTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn ("candidate/" ^ path)
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "input.atlas"
  val ir = bytes "program.ir"
  val cert = bytes "program.cert"
  val dst = bytes "program.kl"
  val pr = bytes "program.proof"
  val tape = bytes "program.tape"
  fun exact name expected =
    let val th = DB.fetch "AtlasProgram" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail ("candidate theorem mismatch " ^ name)
    end
  val _ = if null (DB.axioms "AtlasProgram") then () else raise Fail "AtlasProgram axioms"
  val _ = exact "specialization_sound" “∀src ir cert dst.
    specializes src ir cert ∧ validatesRows ir cert dst ⇒
    ∀x. integerResult (interpretSpec src x) ∧
        invokeRows (wireDefs dst) x = interpretSpec src x”
  val _ = exact "candidate_envelope" “canonicalForm ^src ∧ canonicalForm ^ir ∧
    canonicalForm ^cert ∧ canonicalForm ("(" ++ ^dst ++ ")") ∧ envelope ^ir ^pr ^tape”
  val _ = exact "candidate_specializes" “specializes ^src ^ir ^cert”
  val _ = exact "candidate_emits" “validatesRows ^ir ^cert ^dst”
  val _ = exact "candidate_correct"
    “∀x. integerResult (interpretSpec ^src x) ∧
          invokeRows (wireDefs ^dst) x = interpretSpec ^src x”
in print "PASS candidate audit\n" end;
