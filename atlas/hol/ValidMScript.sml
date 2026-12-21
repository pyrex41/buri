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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; open NamesMTheory; open SlotsMTheory WalkMTheory; val _=new_theory "ValidM";
Definition arityM_def:
 arityM ds f n ⇔ ∃vs b. ALOOKUP ds f=SOME (vs,b) ∧ LENGTH vs=n
End
Definition opArityM_def:
 opArityM (j:num) (n:num) ⇔
 (j=15 ∧ n=3) ∨ (MEM j [19;20;58;37;23;43] ∧ n=1) ∨
 (MEM j [7;29;62;63;16;17;126;134] ∧ n=2)
End
Inductive validM:
[~var:] MEM i vs ⇒ validM ds vs F (Sym i)
[~lit:] validM ds vs F (enc [Sym 8;v])
[~lam:] validM ds (i::vs) F a ⇒ validM ds vs F (enc [Sym 42;Sym i;a])
[~call:] arityM ds f (LENGTH (argsK a)) ∧ validM ds vs T a ⇒
 validM ds vs F (Cell (Sym 5) (Cell (Sym f) a))
[~op:] opArityM j (LENGTH (argsK a)) ∧ validM ds vs T a ⇒ validM ds vs F (Cell (Sym j) a)
[~nil:] validM ds vs T Nil
[~more:] validM ds vs F a ∧ validM ds vs T b ⇒ validM ds vs T (Cell a b)
End
Theorem validScopeM:
 ∀vs m a. validM ds vs m a ⇒ inputM m a ∧ ∀v. freeM v m a ⇒ MEM v vs
Proof
 ho_match_mp_tac validM_ind >> simp [inputM_rules] >> rpt strip_tac >>
 fs [enc_def,freeM_def,opArityM_def] >> gvs [freeM_def,inputM_rules] >> metis_tac []
QED
Definition acceptedM_def:
 acceptedM ds ⇔ arityM ds 2 2 ∧ ALL_DISTINCT (MAP FST ds) ∧
 EVERY (λ(f,vs,e). ALL_DISTINCT vs ∧ validM ds vs F e) ds
End
Theorem acceptedAllocationM:
 acceptedM ds ∧ distinctM site ⇒
 EVERY (rowM sh fr) (programM site sh fr ds) ∧ ALL_DISTINCT (MAP FST (programM site sh fr ds))
Proof
 strip_tac >> irule allocationM >> fs [acceptedM_def,EVERY_MEM] >>
 rpt strip_tac >> PairCases_on ‘e’ >> fs [scopedM_def] >> res_tac >> fs [] >> metis_tac [validScopeM]
QED
val _=export_theory();
