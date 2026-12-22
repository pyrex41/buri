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
  val _ = exact "parameters_exist"
    “∀ds f pats args body rows.
      projectedRows ds
       (VCons (VCons (VCons f (VCons pats VNil)) (VCons args (VCons body VNil))) rows) ⇒
      ∃names. sourceParams ds f = SOME names ∧ projected names pats = SOME args”
  val _ = prove (“parameterCheck "((f (a b c) c))"
        "(k (((f ((q v) (shape hole hole) hole)) (b c) c)))" ∧
       ¬parameterCheck "((f (a b c) c))"
        "(k (((f ((q v) (shape hole hole) hole)) (c b) c)))" ∧
       ¬parameterCheck "((f (a b c) c))"
        "(k (((f ((q v) (shape hole hole) hole)) (a c) c)))"”, EVAL_TAC)
  val _ = exact "candidate_bundle"
    “(canonicalForm ^src ∧ canonicalForm ^ir ∧ canonicalForm ^cert ∧
       canonicalForm ("(" ++ ^dst ++ ")") ∧ envelope ^ir ^pr ^tape) ∧
      argumentContract ^src ^ir ∧
      (keyCheck ^src ^tape ∧ historyCheck ^ir ^cert ^tape) ∧
      parameterCheck ^core ^ir ∧ sameCore ^src ^core ∧
      ∀x. integerResult (interpretSpec ^src x) ∧
          invokeCore ^core (fixedInput ^src) x = interpretSpec ^src x ∧
          invokeRows (wireDefs ^dst) x = interpretSpec ^src x”
  val _ = prove (“¬sameCore "(((main (p x) x)) ())" "((main (p x) p))"”,
      REWRITE_TAC [sameCore_def] >> EVAL_TAC >> simp [])
in print "PASS bundle audit\n" end;
