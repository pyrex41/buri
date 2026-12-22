load "stringSyntax";
load "AtlasBundleTheory";
open AtlasHistoryTheory AtlasBundleTheory;
open AtlasArgumentsTheory buriKLValueTheory;
open HolKernel Parse boolLib bossLib AtlasRowsTheory AtlasProgramTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn ("candidate/" ^ path)
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "input.atlas"
  val core = bytes "program.core"
  val ir = bytes "program.ir"
  val cert = bytes "program.cert"
  val dst = bytes "program.kl"
  val pr = bytes "program.proof"
  val tape = bytes "program.tape"
  fun exact name expected =
    let val th = DB.fetch "AtlasBundle" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail ("candidate theorem mismatch " ^ name)
    end
  val _ = if null (DB.axioms "AtlasBundle") then () else raise Fail "AtlasBundle axioms"

  val _ = exact "same_core_execution"
    “∀src core. sameCore src core ⇒
       ∀x. invokeCore core (fixedInput src) x = interpretSpec src x”
  val _ = exact "core_specialization"
    “∀src core ir cert dst.
      sameCore src core ∧ specializes src ir cert ∧ validatesRows ir cert dst ⇒
      ∀x. integerResult (interpretSpec src x) ∧
          invokeCore core (fixedInput src) x = interpretSpec src x ∧
          invokeRows (wireDefs dst) x = interpretSpec src x”
  val _ = exact "candidate_bundle"
    “(canonicalForm ^src ∧ canonicalForm ^ir ∧ canonicalForm ^cert ∧
       canonicalForm ("(" ++ ^dst ++ ")") ∧ envelope ^ir ^pr ^tape) ∧
      argumentContract ^src ^ir ∧
      (keyCheck ^src ^tape ∧ historyCheck ^ir ^cert ^tape) ∧
      sameCore ^src ^core ∧
      ∀x. integerResult (interpretSpec ^src x) ∧
          invokeCore ^core (fixedInput ^src) x = interpretSpec ^src x ∧
          invokeRows (wireDefs ^dst) x = interpretSpec ^src x”
  val _ = prove (“¬sameCore "(((main (p x) x)) ())" "((main (p x) p))"”,
      REWRITE_TAC [sameCore_def] >> EVAL_TAC >> simp [])
in print "PASS bundle audit\n" end;
