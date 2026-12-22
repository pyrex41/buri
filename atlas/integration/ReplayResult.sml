fun bytes path =
 let val f = BinIO.openIn ("candidate/" ^ path)
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val core = bytes "program.core";
val ir = bytes "program.ir";
val pr = bytes "program.proof";
val tape = bytes "program.tape";
val replay = save_thm ("candidate_derivation",prove(
 “canonicalForm ^core ∧ canonicalForm ^pr ∧ canonicalForm ^tape ∧
    replayProof ^core ^ir ^pr ^tape”, EVAL_TAC));
val _ = save_thm ("replayed_bundle",CONJ replay candidate_bundle);
val _ = export_theory();
