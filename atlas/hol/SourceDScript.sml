open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open Link6Theory RegistryDTheory OriginDTheory RawTheory LocalShapeTheory OnlineContractTheory ActiveKeysTheory;
val _=new_theory "SourceD";
Datatype:
 phaseD = BodyD | ChildrenD | CallD | BranchD num | PolicyD | BinderD | InsideD
End
Definition sourceD_def:
 (sourceD mode z (Cell a b) =
  case mode of
   BodyD => if a = Sym 8 then [] else
     if a = Sym 167 then z::sourceD PolicyD z b else
     if a = Sym 15 then sourceD (BranchD 0) z b else
     if a = Sym 5 then sourceD CallD z b else sourceD ChildrenD z b
  | ChildrenD => sourceD BodyD (Cell (Num 0) z) a ++ sourceD ChildrenD (Cell (Num 1) z) b
  | CallD => sourceD ChildrenD z b
  | BranchD i => sourceD BodyD (Cell (Num (&i)) z) a ++ sourceD (BranchD (SUC i)) z b
  | PolicyD => sourceD BinderD z b
  | BinderD => sourceD InsideD z b
  | InsideD => sourceD BodyD (Cell (Num 0) z) a) ∧
 (sourceD mode z atom = [])
End
Definition checkedD_def:
 checkedD z u v ⇔ EVERY (λpath. MEM path (sourceD BodyD z u)) (liveD NodeD v)
End
Theorem surface_scanD:
 ∀u z. sourceD BodyD z (coreS u) = pathsS z u
Proof Induct >> simp [coreS_def,enc_def,sourceD_def,pathsS_def,quoteD_def]
QED
Theorem chain_scanD:
 ∀xs n. sourceD BodyD (originC n) (rawC xs) = liveD NodeD (residualC n xs s)
Proof Induct >> simp [rawC_def,enc_def,sourceD_def,liveD_def,residualC_def,top6_def,quoteD_def,GSYM (CONJUNCT2 originC_def)]
QED
Theorem surface_sourceD:
 surfaceS z u y c ⇒ checkedD z (coreS u) y
Proof simp [checkedD_def,surface_scanD,EVERY_MEM] >> metis_tac [surface_pathsD]
QED
Theorem checked_registryD:
 MEM (k,h) out ∧ checkedD z u (g k h) ∧ MEM path (liveD NodeD (g k h)) ⇒
 MEM path (sourceD BodyD z u) ∧
 INDEX_OF path (Link6$registry6 g out) = SOME (RegistryD$idsD (Link6$registry6 g out) path)
Proof simp [checkedD_def,EVERY_MEM] >> metis_tac [emitted_originD]
QED
val _=export_theory();

