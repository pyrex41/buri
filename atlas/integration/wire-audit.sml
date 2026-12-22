val _ = load "stringSyntax";
open AtlasNativeTheory AtlasSourceLinkTheory AtlasWireTheory AtlasCheckedTheory;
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
       val tape = file (dir^"/program.tape")
       val accepted = DB.fetch "AtlasWire" ("accepted_"^name)
       val actual = REWRITE_RULE [acceptedW_def] accepted
       val check = “∃p s r d w. parsedW ^src ^core ^ir ^pr p s r d ∧
         readW ^tape = SOME w ∧ allocationWF p ∧ specOnline p s r d ∧
         sc_verify p s r d w ∧ ∀P. P.stack_limit=NONE ⇒
           ∃m b. sourceStore shenFile=SOME m ∧ ∀fuel. b ≤ fuel ⇒
           runB P fuel <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=m|> =
             VDone [] (Normal (VBool T))”
   in if aconv (concl actual) check andalso null (hyp accepted) andalso
       null (free_vars (concl accepted)) andalso
       (Tag.isDisk (Thm.tag accepted) orelse Tag.isEmpty (Thm.tag accepted)) andalso
       aconv (concl expanded) expected andalso null (hyp th) andalso
       null (free_vars (concl th)) andalso null (DB.axioms "AtlasWire") andalso
       (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
      then print ("PASS accepted_"^name^"\nPASS verified_"^name^"\n") else raise Fail name end
 in app audit [("artifact","affine"),("tree","tree")];
    print "PASS wire audit\n" end;
