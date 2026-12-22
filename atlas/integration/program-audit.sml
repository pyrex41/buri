load "stringSyntax";
load "AtlasProgramTheory";
open AtlasArgumentsTheory buriKLValueTheory;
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
  val args = DB.fetch "AtlasArguments" "static_dynamic_arguments"
  val _ = if null (DB.axioms "AtlasArguments") andalso null (hyp args)
             andalso (Tag.isDisk (Thm.tag args) orelse Tag.isEmpty (Thm.tag args))
             andalso aconv (concl args)
               “∀s x. fitsArgs (Both (Static s) (Both Hole (Static VNil)))
                               (VCons s (VCons x VNil))”
          then print "PASS static_dynamic_arguments\n" else raise Fail "argument trace"
  val _ = exact "candidate_arguments" “argumentContract ^src ^ir”
  val _ = exact "candidate_specializes" “specializes ^src ^ir ^cert”
  val _ = exact "candidate_emits" “validatesRows ^ir ^cert ^dst”
  val _ = exact "candidate_correct"
    “∀x. integerResult (interpretSpec ^src x) ∧
          invokeRows (wireDefs ^dst) x = interpretSpec ^src x”
  val _ = prove(“
      interpretSpec "(((main (p x) (if (= x x) x (call absent x)))) (1 2))" 0 = NONE ∧
      interpretSpec "(((main (p x) (call f p x)) (f (x) x)) (1 2))" 0 = NONE ∧
      interpretSpec "(((main (p x) (call f x)) (f (v) v) (f (z) z)) (1 2))" 0 = NONE ∧
      interpretSpec "(((main (p x) (hd p)) (hd (v) v)) (1 2))" 0 = NONE ∧
      ¬canonicalForm "(x -1)" ∧ ¬canonicalForm "(x 1000000000)" ∧
      ¬canonicalForm "(x 12x)" ∧ ¬canonicalForm "(x (1)"”, EVAL_TAC)
in print "PASS candidate audit\n" end;
