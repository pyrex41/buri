val _ = load "stringSyntax";
open AtlasWireTheory AtlasCheckedTheory;
val _ = let
 fun file path =
   let val stream = BinIO.openIn path
   in stringSyntax.fromMLstring
       (Byte.bytesToString (BinIO.inputAll stream before BinIO.closeIn stream)) end
 fun audit (dir,name) =
   let val [src,core,ir,pr] = map (fn f=>file (dir^"/"^f))
           ["input.atlas","program.core","program.ir","program.proof"]
       val th = DB.fetch "AtlasWire" ("verified_"^name)
       val expanded = REWRITE_RULE [verifiedWireW_def] th
       val expected = “∃p s r d. parsedW ^src ^core ^ir ^pr p s r d ∧
           allocationWF p ∧ specOnline p s r d ∧
           ∀P. P.stack_limit=NONE ⇒ checkerAccepts P p s r d ∧
             ∀x. specObsEq (specRun p [s;x]) (specRun r [x])”
   in if aconv (concl expanded) expected andalso null (hyp th) andalso
       null (free_vars (concl th)) andalso null (DB.axioms "AtlasWire") andalso
       (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
      then print ("PASS verified_"^name^"\n") else raise Fail name end
 in app audit [("artifact","affine"),("tree","tree")];
    print "PASS wire audit\n" end;
