open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

open SearchATheory ProverATheory;
val _=new_theory "ShenSearch";
Definition srcChoices_def:
 srcChoices ps = ps ++ MAP (λp. WeakenC p) ps
End
Definition srcCross_def:
 (srcCross f [] bs = []) ∧
 (srcCross f (a::xs) bs = MAP (λb. BuildC f a b) bs ++ srcCross f xs bs)
End
Definition srcSelect_def:
 (srcSelect f a (PairV p q) = [ProjectC f p q a]) ∧ (srcSelect f a k = [])
End
Definition srcProj_def:
 (srcProj f [] = []) ∧ (srcProj f (a::xs) = srcSelect f a (resultC a) ++ srcProj f xs)
End
Definition srcFetch_def:
 (srcFetch [] i = []) ∧
 (srcFetch ((j,k)::ctx) i = if j=i then [UseC i k] else srcFetch ctx i)
End
Definition srcPick_def:
 (srcPick ctx e k [] = NONE) ∧
 (srcPick ctx e k (a::xs) = if checkC ctx e k a then SOME a else srcPick ctx e k xs)
End
