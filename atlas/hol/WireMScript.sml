open AllocationDataTheory;
open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
open VectorHTheory GatherITheory InvertTheory LexicalTheory ScopeETheory DriveETheory Work5Theory RulesETheory TotalETheory IssuedTheory;
open TreeHTheory;
open InductHTheory ForwardHTheory ScopeHTheory BlockHTheory;
open DriverJTheory ContextualJTheory;
open TablesJTheory;
open ContextHTheory ColumnsJTheory CoverageJTheory;
open LocalJTheory AutoEscapeTheory FreshJTheory;
open ProjectKTheory ScopeKTheory RejectKTheory RejectHTheory WitnessJTheory;
open BoundsKTheory ColumnsKTheory ContextualKTheory DriverKTheory CaptureJTheory LocalETheory;
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; open NamesMTheory; open SlotsMTheory WalkMTheory; val _=new_theory "WireM";
Definition headerM_def:
 headerM p path=quoteD (enc [p;path])
End
Definition policyM_def:
 policyM hdr=HD (argsK (EL 1 (argsK hdr)))
End
(* Domain: annotated residuals with valid nonempty paths. *)
Definition wireLowerM_def:
 (wireLowerM name fr T Nil xs=Nil) ∧
 (wireLowerM name fr T (Cell a b) xs=Cell (wireLowerM name fr F a xs) (wireLowerM name fr T b xs)) ∧
 (wireLowerM name fr F (Sym i) xs=Sym i) ∧
 (wireLowerM name fr F (Cell (Sym 8) rest) xs=Cell (Sym 8) rest) ∧
 (wireLowerM name fr F (Cell (Sym 167) (Cell h (Cell (Sym i) (Cell b Nil)))) xs=
    if policyM h=fr then
     let z=markerM name (i::xs) in
      enc [Sym 900;Sym z;enc [Sym 42;Sym i;enc [Sym 134;Sym z;wireLowerM name fr F b (i::z::xs)]]]
    else enc [Sym 42;Sym i;wireLowerM name fr F b (i::xs)]) ∧
 (wireLowerM name fr F (Cell (Sym 38) (Cell p (Cell b Nil))) xs=
     enc [Sym 38;p;wireLowerM name fr F b xs]) ∧
 (wireLowerM name fr F (Cell (Sym 39) (Cell k (Cell a (Cell w Nil)))) xs=
     enc [Sym 39;k;wireLowerM name fr T a xs;w]) ∧
 (wireLowerM name fr F (Cell t a) xs=Cell t (wireLowerM name fr T a xs))
End
Theorem readM:
 policyM (headerM p path)=p
Proof simp [policyM_def,headerM_def,quoteD_def,enc_def,argsK_def]
QED
val _=export_theory();
