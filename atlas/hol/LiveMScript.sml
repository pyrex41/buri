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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; open NamesMTheory; open SlotsMTheory WalkMTheory; open WireMTheory;
val _=new_theory "LiveM";
Definition numNameM_def:
 numNameM (base:num) (i:num)=base+i
End
Theorem nameStepM:
 nextM (numNameM base) xs i =
 if MEM (numNameM base i) xs then nextM (numNameM base) xs (SUC i) else i
Proof irule stepM >> simp [distinctM_def,numNameM_def]
QED
val _=computeLib.del_funs [nextM_def];
val _=computeLib.add_funs [nameStepM];
val _=computeLib.upd_compset intReduce.add_int_compset;
Theorem source0M:
 programM (numNameM 2000) (Sym 901) (Sym 902) [(2,[113;36],(enc [(Sym 42);(Sym 57);(Sym 113)]))] = [(2,(enc [(Sym 113);(Sym 36)]),(enc [(Sym 167);(Sym 902);(Sym 57);(Sym 113)]))]
Proof EVAL_TAC
QED
Theorem source1M:
 programM (numNameM 2000) (Sym 901) (Sym 902) [(2,[113;36],(enc [(Sym 42);(Sym 113);(enc [(Sym 42);(Sym 113);(Sym 113)])]))] = [(2,(enc [(Sym 113);(Sym 36)]),(enc [(Sym 5);(Sym 2000)]));(2001,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 113);(Sym 113)])])])])])])])])])])])])])])])])]));(2000,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 113);(enc [(Sym 5);(Sym 2001)])])])])])])])])])])])])])])])])])]))]
Proof EVAL_TAC
QED
Theorem source2M:
 programM (numNameM 2000) (Sym 901) (Sym 902) [(2,[113;36],(enc [(Sym 7);(enc [(Sym 42);(Sym 36);(Sym 36)]);(enc [(Sym 42);(Sym 36);(enc [(Sym 42);(Sym 462);(Sym 36)])])]));(2000,[],(enc [(Sym 8);(Num 1)]));(2002,[],(enc [(Sym 8);(Num 2)]))] = [(2,(enc [(Sym 113);(Sym 36)]),(enc [(Sym 7);(enc [(Sym 5);(Sym 2001)]);(enc [(Sym 5);(Sym 2003)])]));(2000,(enc []),(enc [(Sym 8);(Num 1)]));(2002,(enc []),(enc [(Sym 8);(Num 2)]));(2001,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 36);(Sym 36)])])])])])])])])])])])])])])])])]));(2003,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 36);(enc [(Sym 167);(Sym 902);(Sym 462);(Sym 36)])])])])])])])])])])])])])])])])])]))]
Proof EVAL_TAC
QED
Theorem source3M:
 programM (numNameM 2000) (Sym 901) (Sym 902) [(2,[113;36],(enc [(Sym 126);(enc [(Sym 42);(Sym 36);(enc [(Sym 42);(Sym 113);(enc [(Sym 5);(Sym 36);(enc [(Sym 126);(enc [(Sym 42);(Sym 36);(Sym 36)]);(Sym 36)])])])]);(Sym 113)]));(36,[131],(enc [(Sym 43);(Sym 131)]))] = [(2,(enc [(Sym 113);(Sym 36)]),(enc [(Sym 126);(enc [(Sym 5);(Sym 2000)]);(Sym 113)]));(36,(enc [(Sym 131)]),(enc [(Sym 43);(Sym 131)]));(2001,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 36);(Sym 36)])])])])])])])])])])])])])])])])]));(2000,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 36);(enc [(Sym 167);(Sym 902);(Sym 113);(enc [(Sym 5);(Sym 36);(enc [(Sym 126);(enc [(Sym 5);(Sym 2001)]);(Sym 36)])])])])])])])])])])])])])])])])])])])]))]
Proof EVAL_TAC
QED
Theorem source4M:
 programM (numNameM 2000) (Sym 901) (Sym 902) [(2,[113;36],(enc [(Sym 42);(Sym 462);(enc [(Sym 7);(enc [(Sym 8);(enc [(Sym 42);(Sym 462);(Sym 36)])]);(enc [(Sym 42);(Sym 36);(Sym 462)])])]))] = [(2,(enc [(Sym 113);(Sym 36)]),(enc [(Sym 5);(Sym 2000)]));(2000,(enc []),(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 462);(enc [(Sym 7);(enc [(Sym 8);(enc [(Sym 42);(Sym 462);(Sym 36)])]);(enc [(Sym 167);(Sym 902);(Sym 36);(Sym 462)])])])])])])])])])])])])])])])])])])]))]
Proof EVAL_TAC
QED
Theorem lower0M:
 wireLowerM (numNameM 1000) (Sym 902) F (enc [(Sym 167);(enc [(Sym 8);(enc [(Sym 902);(enc [(Sym 2)])])]);(Sym 1002);(enc [(Sym 8);(Num 40)])]) [1000;1001] = (enc [(Sym 900);(Sym 1003);(enc [(Sym 42);(Sym 1002);(enc [(Sym 134);(Sym 1003);(enc [(Sym 8);(Num 40)])])])])
Proof EVAL_TAC
QED
Theorem lower1M:
 wireLowerM (numNameM 1000) (Sym 902) F (enc [(Sym 167);(enc [(Sym 8);(enc [(Sym 902);(enc [(Sym 2)])])]);(Sym 57);(enc [(Sym 167);(enc [(Sym 8);(enc [(Sym 902);(enc [(Num 0);(Sym 2)])])]);(Sym 469);(enc [(Sym 7);(Sym 36);(Sym 57)])])]) [36] = (enc [(Sym 900);(Sym 1000);(enc [(Sym 42);(Sym 57);(enc [(Sym 134);(Sym 1000);(enc [(Sym 900);(Sym 1001);(enc [(Sym 42);(Sym 469);(enc [(Sym 134);(Sym 1001);(enc [(Sym 7);(Sym 36);(Sym 57)])])])])])])])
Proof EVAL_TAC
QED
Theorem lower2M:
 wireLowerM (numNameM 1000) (Sym 902) F (enc [(Sym 167);(enc [(Sym 8);(enc [(Sym 901);(enc [(Sym 2)])])]);(Sym 36);(enc [(Sym 19);(enc [(Sym 8);(enc [(Sym 167);(Sym 36)])])])]) [36] = (enc [(Sym 42);(Sym 36);(enc [(Sym 19);(enc [(Sym 8);(enc [(Sym 167);(Sym 36)])])])])
Proof EVAL_TAC
QED
Theorem lower3M:
 wireLowerM (numNameM 1000) (Sym 902) F (enc [(Sym 39);(enc [(Sym 2);(enc [(Sym 9)])]);(enc [(enc [(Sym 38);(Sym 9);(enc [(Sym 167);(enc [(Sym 8);(enc [(Sym 902);(enc [(Sym 2)])])]);(Sym 57);(Sym 113)])])]);(Sym 72)]) [113] = (enc [(Sym 39);(enc [(Sym 2);(enc [(Sym 9)])]);(enc [(enc [(Sym 38);(Sym 9);(enc [(Sym 900);(Sym 1000);(enc [(Sym 42);(Sym 57);(enc [(Sym 134);(Sym 1000);(Sym 113)])])])])]);(Sym 72)])
Proof EVAL_TAC
QED
val _=export_theory();
