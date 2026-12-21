open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

open ProofWireATheory ShenSearchTheory SolveATheory;
val _=new_theory "WireReplayA";
val input=TextIO.openIn "liveproofs.txt";
val [arg1,leaf1,arg2,leaf2]=map (fn s=>Parse.typedTerm [QUOTE s] “:datum”)
  (String.tokens (fn c=>c = #"\n") (TextIO.inputAll input));
val _=TextIO.closeIn input;
Theorem emitted_terms:
 OPTION_MAP wireA (srcSolve [(113,ExactV (Num 40));(36,AnyV)]
   (More (packet (Var 113)) (Lit Nil)) (PairV (pairClaim (Num 40)) (ExactV Nil))) = SOME ^arg1 ∧
 OPTION_MAP wireA (srcSolve [(57,pairClaim (Num 40))] pickBody (ExactV (Num 40))) = SOME ^leaf1 ∧
 ^arg1 = ^arg2 ∧ ^leaf1 = ^leaf2
Proof EVAL_TAC
QED
Theorem reject_bad_tag:
 specDecode ([],enc [Sym 201;Num 40;Num 41]) = NONE
Proof EVAL_TAC
QED
val _=export_theory();
