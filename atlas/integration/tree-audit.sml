load "stringSyntax";
load "AtlasTreeTheory";
load "intLib";
open HolKernel Parse boolLib bossLib AtlasTreeTheory buriObservationTheory
     buriKLSyntaxTheory buriKLValueTheory integerTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "tree.atlas"
  val dst = bytes "tree.kl"
  fun exact name expected =
    let val th = DB.fetch "AtlasTree" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail ("tree theorem mismatch " ^ name)
    end
  val _ = app (fn n => if null (DB.axioms n) then () else raise Fail n)
    ["AtlasTree","AtlasAffine","AtlasSourceParse","buriKLExamples","buriKLParse","buriKLControl"]
  val _ = exact "tree_spec"
    “∀x. treeSource ^src x = SOME (VDone [] (Normal (VNum (NInt (3*x + 2)))))”
  val _ = exact "tree_impl"
    “∀x. treeTarget ^dst x = SOME (VDone [] (Normal (VNum (NInt (3*x + 2)))))”
  val _ = exact "tree_equivalence" “∀x. treeTarget ^dst x = treeSource ^src x”
  fun check name goal =
    let val th = prove(goal, EVAL_TAC >> intLib.ARITH_TAC) in print_thm th; print "\n";
      if aconv (concl th) goal andalso null (hyp th) then print ("PASS " ^ name ^ "\n")
      else raise Fail name
    end
  val _ = app (fn name => let val changed = bytes (name ^ ".kl") in
    check name “treeTarget ^changed 5 ≠ SOME (VDone [] (Normal (VNum (NInt 17))))” end)
    ["operator","helper","missing","duplicate","extra"]
  val reordered = bytes "reordered.kl"
  val _ = check "reordered" “treeTarget ^reordered 5 = SOME (VDone [] (Normal (VNum (NInt 17))))”
  val bad = bytes "scope.atlas"
  val _ = check "unbound" “treeSource ^bad 5 = NONE”
in print "PASS tree audit\n" end;
