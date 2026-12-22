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
Theorem replay_validated_semantics:
 ∀src core ir proof tape cert dst.
   replayProof core ir proof tape ∧ sameCore src core ∧
   specializes src ir cert ∧ validatesRows ir cert dst ⇒
   (∃entry rows tag key proofs.
      OPTION_MAP numbers (formsN ir) = SOME (VCons entry (VCons rows VNil)) ∧
      OPTION_MAP numbers (formsN proof) =
        SOME (VCons tag (VCons key (VCons proofs VNil))) ∧
      tag = atomV "atlas-v3" ∧ key = entry ∧
      reconstructed core tape rows proofs) ∧
   ∀x. invokeRows (wireDefs dst) x = interpretSpec src x
Proof
 metis_tac [replayProof_rows, core_specialization]
QED
val _ = save_thm ("replayed_bundle",CONJ replay candidate_bundle);
val _ = export_theory();
