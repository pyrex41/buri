open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

open CoreReadTheory;
val _=new_theory "ProofWireA";
Definition sizeW_def:
 (sizeW (Cell a b) = SUC (sizeW a + sizeW b)) ∧ (sizeW _ = 0)
End
Definition nthW_def:
 (nthW 0 x = leftD x) ∧ (nthW (SUC n) x = nthW n (rightD x))
End
val nthW_compute=DB.fetch "ProofWireA" "nthW_compute";
Definition readKey_def:
 (readKey 0 x = NONE) ∧
 (readKey (SUC n) x =
  if x = Sym 9 then SOME AnyV else
  if nthW 0 x = Sym 8 then SOME (ExactV (nthW 1 x)) else
  if nthW 0 x = Sym 86 then
   OPTION_BIND (readKey n (nthW 1 x)) (λa. OPTION_MAP (PairV a) (readKey n (nthW 2 x)))
  else NONE)
End
Theorem key_roundtrip:
 ∀k n. sizeW (keyC k) < n ⇒ readKey n (keyC k) = SOME k
Proof
 Induct >> Cases_on ‘n’ >> simp [readKey_def,keyC_def,shapeD_def,quoteD_def,sizeW_def,
 nthW_compute,leftD_def,rightD_def] >> rpt strip_tac >>
 ‘sizeW (keyC k) < n' ∧ sizeW (keyC k') < n'’ by decide_tac >> simp []
QED
Definition wireA_def:
 (wireA (UseC i p) = enc [Sym 200;Sym i;keyC p]) ∧
 (wireA (GiveC v) = enc [Sym 201;v]) ∧
 (wireA (BuildC f a b) = enc [Sym 202;if f then Sym 7 else Sym 203;wireA a;wireA b]) ∧
 (wireA (EventC a) = enc [Sym 204;wireA a]) ∧
 (wireA (ProjectC f p q a) = enc [Sym 54;if f then Sym 19 else Sym 20;keyC p;keyC q;wireA a]) ∧
 (wireA (WeakenC a) = enc [Sym 205;wireA a])
End
Definition readW_def:
 (readW 0 x = NONE) ∧
 (readW (SUC n) x =
  if nthW 0 x = Sym 200 then OPTION_MAP (UseC (symbolD (nthW 1 x))) (readKey n (nthW 2 x)) else
  if nthW 0 x = Sym 201 then SOME (GiveC (nthW 1 x)) else
  if nthW 0 x = Sym 202 then OPTION_BIND (readW n (nthW 2 x))
    (λa. OPTION_MAP (BuildC (nthW 1 x = Sym 7) a) (readW n (nthW 3 x))) else
  if nthW 0 x = Sym 204 then OPTION_MAP EventC (readW n (nthW 1 x)) else
  if nthW 0 x = Sym 54 then OPTION_BIND (readKey n (nthW 2 x)) (λp.
    OPTION_BIND (readKey n (nthW 3 x)) (λq.
      OPTION_MAP (ProjectC (nthW 1 x = Sym 19) p q) (readW n (nthW 4 x)))) else
  if nthW 0 x = Sym 205 then OPTION_MAP WeakenC (readW n (nthW 1 x)) else NONE)
End
Theorem proof_roundtrip:
 ∀pf n. sizeW (wireA pf) < n ⇒ readW n (wireA pf) = SOME pf
Proof
 Induct >> Cases_on ‘n’ >> simp [wireA_def,enc_def,sizeW_def,readW_def,
 nthW_compute,leftD_def,rightD_def,symbolD_def] >> rpt strip_tac >>
 TRY (Cases_on ‘b’ >> fs [sizeW_def]) >>
 rpt (FIRST [qpat_x_assum ‘∀n. _’ (qspec_then ‘n'’ assume_tac)]) >>
 fs [key_roundtrip]
QED




Definition namesW_def:
 (namesW (UseC i p) = [i]) ∧ (namesW (GiveC v) = []) ∧
 (namesW (BuildC f a b) = namesW a ++ namesW b) ∧
 (namesW (EventC a) = namesW a) ∧ (namesW (WeakenC a) = namesW a) ∧
 (namesW (ProjectC f p q a) = namesW a)
End
Definition specWellEncoded_def:
 specWellEncoded (names:string list,pf) ⇔ ALL_DISTINCT names ∧
 EVERY (λi. i < LENGTH names) (namesW pf)
End
Definition specNamesInjective_def:
 specNamesInjective (names:string list,pf) ⇔ ∀i j. MEM i (namesW pf) ∧ MEM j (namesW pf) ⇒
 ((EL i names = EL j names) ⇔ i=j)
End
Definition specEncode_def:
 specEncode (names:string list,pf) = (names,wireA pf)
End
Definition specDecode_def:
 specDecode (names,x) = OPTION_BIND (readW (SUC (sizeW x)) x)
 (λpf. if wireA pf = x ∧ specWellEncoded (names,pf) then SOME (names,pf) else NONE)
End
Theorem proof_encoding_faithful:
 ∀bundle. specWellEncoded bundle ⇒ specDecode (specEncode bundle) = SOME bundle ∧ specNamesInjective bundle
Proof
 Cases >> simp [specDecode_def,specEncode_def,proof_roundtrip,specNamesInjective_def] >>
 rw [specWellEncoded_def,EVERY_MEM] >> metis_tac [ALL_DISTINCT_EL_IMP]
QED
Theorem decode_canonical:
 ∀w b. specDecode w = SOME b ⇒ specWellEncoded b ∧ specEncode b = w
Proof Cases >> simp [specDecode_def] >> rpt strip_tac >> gvs [specEncode_def]
QED
val _=export_theory();

