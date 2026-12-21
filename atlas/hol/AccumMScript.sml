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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; open NamesMTheory; open SlotsMTheory WalkMTheory; open ValidMTheory;val _=new_theory "AccumM";
Definition accumM_def:
 (accumM site names sh fr T Nil vs n ds = (Nil,n,ds)) ∧
 (accumM site names sh fr T (Cell a b) vs n ds =
   let (x,j,as1)=accumM site names sh fr F a vs n ds;
       (y,k,as2)=accumM site names sh fr T b vs j as1
   in (Cell x y,k,as2)) ∧
 (accumM site names sh fr F (Cell (Sym 8) rest) vs n ds = (Cell (Sym 8) rest,n,ds)) ∧
 (accumM site names sh fr F (Cell (Sym 42) (Cell (Sym i) (Cell b Nil))) vs n ds =
   if ¬capturesM vs (enc [Sym 42;Sym i;b]) then
    let j=nextM site names n;
        (y,k,as1)=accumM site names sh fr F b [i] (SUC j) ds
    in (enc [Sym 5;Sym (site j)],k,(site j,Nil,padM 16 (closureM sh i y))::as1)
   else let (y,k,as1)=accumM site names sh fr F b (i::vs) n ds in (closureM fr i y,k,as1)) ∧
 (accumM site names sh fr F (Cell tag args) vs n ds =
   let (y,k,as1)=accumM site names sh fr T args vs n ds in (Cell tag y,k,as1)) ∧
 (accumM site names sh fr F (Sym i) vs n ds = (Sym i,n,ds))
End
Definition pushM_def:
 pushM ds (y,k,lifts)=(y,k,REVERSE lifts ++ ds)
End
Theorem accumulatorM:
 ∀m e. inputM m e ⇒ ∀vs n ds. accumM site names sh fr m e vs n ds =
 pushM ds (walkM site names sh fr m e vs n)
Proof
 ho_match_mp_tac inputM_ind >> rpt strip_tac >>
 simp [accumM_def,walkM_def,enc_def,pushM_def] >> rw [] >>
 rpt (pairarg_tac >> gvs [pushM_def]) >> gvs [pushM_def]
QED
Definition emitM_def:
 (emitM site names sh fr [] n ds=REVERSE ds) ∧
 (emitM site names sh fr ((f:num,vs:num list,e)::rest) n ds=
  let (y,k,as1)=accumM site names sh fr F e vs n ds
  in (f,enc (MAP Sym vs),y)::emitM site names sh fr rest k as1)
End
Theorem emissionM:
 ∀p n ds. EVERY scopedM p ⇒ emitM site names sh fr p n ds =
 let (ys,k,lifts)=defsM site names sh fr p n in ys++REVERSE ds++lifts
Proof
 Induct >> simp [emitM_def,defsM_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [scopedM_def] >> rpt strip_tac >> simp [emitM_def,defsM_def,accumulatorM] >>
 rpt (pairarg_tac >> gvs [pushM_def]) >> gvs [pushM_def]
QED
Theorem sourceCorrespondenceM:
 acceptedM p ⇒ emitM site (MAP FST p) sh fr p 0 [] = programM site sh fr p
Proof
 strip_tac >>
 ‘EVERY scopedM p’ by
 (fs [acceptedM_def,EVERY_MEM] >> rpt strip_tac >> PairCases_on ‘e’ >>
  fs [scopedM_def] >> res_tac >> fs [] >> metis_tac [validScopeM]) >>
 simp [emissionM,programM_def]
QED
Theorem emittedAllocationM:
 acceptedM p ∧ distinctM site ⇒
 EVERY (rowM sh fr) (emitM site (MAP FST p) sh fr p 0 []) ∧
 ALL_DISTINCT (MAP FST (emitM site (MAP FST p) sh fr p 0 []))
Proof simp [sourceCorrespondenceM] >> metis_tac [acceptedAllocationM,sourceCorrespondenceM]
QED
val _=export_theory();
