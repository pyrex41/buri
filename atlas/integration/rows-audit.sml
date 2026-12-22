load "stringSyntax";
load "AtlasRowsTheory";
load "intLib";
open HolKernel Parse boolLib bossLib AtlasTreeTheory AtlasRowsTheory
     buriKLExamplesTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "tree.atlas"
  val dst = bytes "tree.kl"
  val ir = bytes "tree.ir"
  val cert = bytes "tree.cert"
  fun exact name expected =
    let val th = DB.fetch "AtlasRows" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail name
    end
  val _ = if null (DB.axioms "AtlasRows") then () else raise Fail "AtlasRows axioms"
  val _ = exact "validated_execution" “∀ir cert bytes. validatesRows ir cert bytes ⇒
    ∃ds. certifiedRows ir cert = SOME ds ∧ wireDefs bytes = SOME ds ∧
      ∀entry fuel world.
       OPTION_MAP (λrows. go fuel (installAll rows entry) world) (wireDefs bytes) =
       SOME (go fuel (installAll ds entry) world)”
  val _ = exact "tree_bundle"
    “(entryMatches ^src ^ir ∧ validatesRows ^ir ^cert ^dst) ∧
      (∀x. treeTarget ^dst x = treeSource ^src x)”
  val bad = bytes "helper.kl"
  val wrong = bytes "wrong.cert"
  val mismatch = prove(“¬validatesRows ^ir ^cert ^bad ∧ ¬validatesRows ^ir ^wrong ^dst”, EVAL_TAC >> intLib.ARITH_TAC)
in print_thm mismatch; print "\nPASS rows audit\n" end;
