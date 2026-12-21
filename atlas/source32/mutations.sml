load "AtlasSourceTheory";load "stringSyntax";
open HolKernel Parse boolLib bossLib AtlasSourceTheory;
val _=let
 fun read path=let val f=BinIO.openIn path
  in stringSyntax.fromMLstring(Byte.bytesToString(BinIO.inputAll f before BinIO.closeIn f)) end
 fun check tag=let val s=read(tag^".shen")
   val want=if tag="unbound" then “NONE:string option” else “SOME ^(read(if tag="scope" then "scope-renamed.kl" else tag^".kl"))”
   val th=EVAL “compileS (block ^s)”
  in if aconv (rhs(concl th)) want andalso null(hyp th) andalso
        (Tag.isEmpty(Thm.tag th) orelse Tag.isDisk(Thm.tag th))
     then print ("PASS "^tag^"\n") else raise Fail tag end
 in app check ["alpha","catch","scope","unbound"] end;
