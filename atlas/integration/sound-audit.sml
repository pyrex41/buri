val _ = load "stringSyntax";
open AtlasSoundTheory AtlasWireTheory AtlasNativeTheory AtlasSourceLinkTheory;
val _ = let
 fun exact name expected =
   let val th = DB.fetch "AtlasSound" name
   in if aconv (concl th) expected andalso null (hyp th) andalso
         null (free_vars (concl th)) andalso
         (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
      then print ("PASS "^name^"\n") else raise Fail name end
 val _ = if null (DB.axioms "AtlasSound") then () else raise Fail "AtlasSound axioms"
 val _ = exact "validatesW_def"
   “∀P src core ir pr tape. validatesW P src core ir pr tape ⇔
      ∃p s r d w. parsedW src core ir pr p s r d ∧ readW tape=SOME w ∧
        allocationWF p ∧ entry29 r=rootKey s ∧ checksW P p s r d w”
 val _ = exact "checksW_def"
   “∀P p s r d w. checksW P p s r d w ⇔
      ∃m fuel. sourceStore shenFile=SOME m ∧
        runB P fuel <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=m|> =
          VDone [] (Normal (VBool T))”
 val _ = exact "exact_check"
   “∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
      (checksW P p s r d w ⇔ sc_verify p s r d w)”
 val _ = exact "serialized_sound"
   “∀P src core ir pr tape p s r d x.
      P.stack_limit=NONE ∧ validatesW P src core ir pr tape ∧
      parsedW src core ir pr p s r d ⇒
      specObsEq (specRun p [s;x]) (specRun r [x])”
 val _ = exact "validated_observations"
   “∀P src core ir pr tape.
      P.stack_limit=NONE ∧ validatesW P src core ir pr tape ⇒
      ∃p s r d. parsedW src core ir pr p s r d ∧
        ∀x. specObsEq (specRun p [s;x]) (specRun r [x])”
 val _ = exact "wrong_entry_rejected"
   “∀src core ir pr p s r d. parsedW src core ir pr p s r d ∧
      entry29 r ≠ rootKey s ⇒ ∀P tape. ¬validatesW P src core ir pr tape”
 fun audit (dir,name) =
   let fun bytes path =
         let val f = BinIO.openIn (dir^"/"^path)
         in stringSyntax.fromMLstring
              (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
       val [src,core,ir,pr,tape] = map bytes
          ["input.atlas","program.core","program.ir","program.proof","program.tape"]
   in exact ("validates_"^name)
     “∀P. P.stack_limit=NONE ⇒ validatesW P ^src ^core ^ir ^pr ^tape” end
 in app audit [("artifact","affine"),("tree","tree")];
    print "PASS guarded specialization audit\n" end;
