open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

val _=new_theory "SearchA";
Definition choicesA_def:
 choicesA xs = xs ++ MAP WeakenC xs
End
Definition crossA_def:
 crossA f xs ys = FLAT (MAP (λa. MAP (BuildC f a) ys) xs)
End
Definition projectA_def:
 projectA f a = case resultC a of PairV p q => [ProjectC f p q a] | _ => []
End
Definition variableA_def:
 variableA ctx i = case ALOOKUP ctx i of NONE => [] | SOME k => [UseC i k]
End
Definition proofsA_def:
 (proofsA ctx (Var i) = choicesA (variableA ctx i)) ∧
 (proofsA ctx (Lit v) = choicesA [GiveC v]) ∧
 (proofsA ctx (More a b) = choicesA (crossA F (proofsA ctx a) (proofsA ctx b))) ∧
 (proofsA ctx (Prim ConsK (More a (More b (Lit Nil)))) =
    choicesA (crossA T (proofsA ctx a) (proofsA ctx b))) ∧
 (proofsA ctx (Prim PerformK (More a (Lit Nil))) =
    choicesA (MAP EventC (proofsA ctx a))) ∧
 (proofsA ctx (Prim HdK (More a (Lit Nil))) =
    choicesA (FLAT (MAP (projectA T) (proofsA ctx a)))) ∧
 (proofsA ctx (Prim TlK (More a (Lit Nil))) =
    choicesA (FLAT (MAP (projectA F) (proofsA ctx a)))) ∧
 (proofsA ctx other = [])
End
Definition specProve_def:
 specProve ctx e k = FIND (checkC ctx e k) (proofsA ctx e)
End
val _=export_theory();

