open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory AtlasSourceTheory AtlasSourceParseTheory
     AtlasAffineTheory AtlasTreeTheory AtlasRowsTheory AtlasProgramTheory
     AtlasHistoryTheory;
open AtlasBundleTheory;
val _ = new_theory "AtlasDerivation";

Definition packV_def:
 (packV [] = VNil) ∧ (packV (x::xs) = VCons x (packV xs))
End
Definition atomV_def:
 atomV s = VSym (t s)
End
Definition unquoteV_def:
 (unquoteV (VCons tag (VCons v VNil)) = if tag = atomV "q" then SOME v else NONE) ∧
 (unquoteV _ = NONE)
End
