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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; open BoundaryLTheory AgendaTheory pred_setTheory NamesMTheory WalkMTheory ValidMTheory AccumMTheory SlotsMTheory; open InvariantNTheory ProvenanceNTheory; open PublicOTheory LiveMTheory; open ExecOTheory RegistryDTheory WireMTheory; val _=new_theory "LinkO";
Datatype:
 readModeO = NodeO | ArgsO | BranchO num | QuoteO | CallO | HeaderO | BinderO datum
           | OnlyO | KeyO | ActualO | ViewO
End
Definition makeO_def:
 makeO tag a =
 if tag=Sym 126 then (case a of More f (More x _) => Invoke f x | _ => ARB)
 else if tag=Sym 134 then (case a of More f (More x _) => SeqK f x | _ => ARB)
 else if tag=Sym 15 then (case a of More g (More l (More r _)) => IfK g l r | _ => ARB)
 else Prim (if tag=Sym 19 then HdK else if tag=Sym 20 then TlK else if tag=Sym 37 then PairK
   else if tag=Sym 58 then NumK else if tag=Sym 7 then ConsK else if tag=Sym 17 then EqK
   else if tag=Sym 29 then AddK else if tag=Sym 62 then SubK else if tag=Sym 63 then MulK
   else if tag=Sym 16 then LtK else if tag=Sym 43 then PerformK else if tag=Sym 23 then RaiseK else ARB) a
End
Definition readO_def:
 (readO dst lab m path vs (Cell a b) =
 case m of
   NodeO =>
     if a=Sym 8 then readO dst lab QuoteO path vs b else
     if a=Sym 167 then readO dst lab HeaderO path vs b else
     if a=Sym 5 then readO dst lab CallO path vs b else
     if a=Sym 39 then readO dst lab KeyO path vs b else
     if a=Sym 38 then readO dst lab ViewO path vs b else
     makeO a (readO dst lab (if a=Sym 15 then BranchO 0 else ArgsO) path vs b)
 | ArgsO => More (readO dst lab NodeO (Cell (Num 0) path) vs a)
                 (readO dst lab ArgsO (Cell (Num 1) path) vs b)
 | BranchO i => More (readO dst lab NodeO (Cell (Num (&i)) path) vs a)
                     (readO dst lab (BranchO (SUC i)) path vs b)
 | QuoteO => Lit a
 | CallO => Named (unsymJ a) (readO dst lab ArgsO path vs b)
 | KeyO => Named (lab a) (readO dst lab ActualO path vs b)
 | ActualO => readO dst lab ArgsO path vs a
 | ViewO => readO dst lab OnlyO path vs b
 | OnlyO => readO dst lab NodeO path vs a
 | HeaderO => readO dst lab (BinderO a) path vs b
 | BinderO hdr =>
    let i=unsymJ a;
        origin=if dst then fieldL 1 (fieldL 1 hdr) else path;
        z=markerM slotO (i::vs)
    in if dst ∧ policyM hdr=Sym 902 then
        slotM z (codeD origin) i (readO dst lab OnlyO (Cell (Num 0) path) (i::z::vs) b)
       else Lam (codeD origin) (SOME i) (readO dst lab OnlyO (Cell (Num 0) path) (i::vs) b)) ∧
 (readO dst lab m path vs (Sym i)=Var i) ∧
 (readO dst lab m path vs Nil=Lit Nil)
End
Definition sourceO_def:
 sourceO i e=readO F (λx. 0) NodeO (enc [Sym i]) [] e
End
Definition paramsO_def:
 paramsO r key=formJ (FST (THE (ALOOKUP (MAP splitJ (argsK r)) key)))
End
Definition targetO_def:
 targetO r lab key e=readO T lab NodeO Nil (paramsO r key) e
End
Definition linkO_def:
 linkO p r d=linkJ sourceO (targetO r) p r d
End
Theorem paramsRowsO:
 MAP splitJ (argsK (bodiesI recs)) =
 MAP (λ(k,v,y,c). (k,v,y)) recs
Proof
 simp [bodiesI_def,unpack5,MAP_MAP_o] >> irule MAP_CONG >> simp [] >>
 rpt gen_tac >> PairCases_on ‘x’ >> simp [splitJ_def,rowD_def]
QED
Theorem paramsRowO:
 specUniqueTargets r d ∧ zipG r d=SOME recs ∧ MEM (key,v,y,c) recs ⇒
 paramsO r key=formJ v
Proof
 simp [specUniqueTargets_def] >> strip_tac >> gvs [zip_exactG] >>
 simp [paramsO_def,paramsRowsO] >>
 ‘ALOOKUP (MAP (λ(k,v,y,c). (k,v,y)) recs) key=SOME (v,y)’ suffices_by simp [] >>
 irule ALOOKUP_ALL_DISTINCT_MEM >> conj_tac
 >- (‘MAP FST (MAP (λ(k,v,y,c). (k,v,y)) recs)=MAP FST recs’ suffices_by simp [] >>
     simp [MAP_MAP_o] >> irule MAP_CONG >> simp [] >> rpt gen_tac >> PairCases_on ‘x’ >> simp []) >>
 simp [MEM_MAP] >> qexists_tac ‘(key,v,y,c)’ >> simp []
QED
Theorem makerLinkO:
 specUniqueTargets r d ∧ zipG r d=SOME recs ∧ MEM (key,Nil,z,c) recs ∧
 z=enc [Sym 167;quoteD (enc [Sym 902;path]);Sym y;syntaxN (quoteD s) y] ⇒
 targetO r (labelsJ r) key z =
 slotM (markerM slotO [y]) (codeD path) y (counterN (Lit s) y)
Proof
 strip_tac >> drule_all paramsRowO >>
 strip_tac >> gvs [targetO_def,formJ_def,syntaxN_def,enc_def,quoteD_def,argsK_def,counterN_def] >>
 rpt (CHANGED_TAC (simp [Once readO_def,makeO_def,policyM_def,unsymJ_def,fieldL_def,argsK_def]))
QED
Theorem makerSourceO:
 sourceO i (enc [Sym 167;Sym 902;Sym y;syntaxN (Sym x) y])=
 Lam (codeD (enc [Sym i])) (SOME y) (counterN (Var x) y)
Proof simp [sourceO_def,syntaxN_def,enc_def,counterN_def] >> rpt (CHANGED_TAC (simp [Once readO_def,makeO_def,unsymJ_def]))
QED
Theorem makerO:
 specWF p ∧ specOnline p st r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc [quoteD s]],Nil,z,c) recs ∧
 issuedK (linkO p r d) p ((enc [Sym i;enc [quoteD s]],Nil,z,c),P) ∧
 ALOOKUP (defsE p) i=SOME (formalsE [x],enc [Sym 167;Sym 902;Sym y;syntaxN (Sym x) y]) ∧ x ≠ y ⇒
 alignedK (linkO p r d) ((enc [Sym i;enc [quoteD s]],Nil,z,c),P)
Proof
 strip_tac >>
 ‘z=enc [Sym 167;quoteD (enc [Sym 902;enc [Sym i]]);Sym y;syntaxN (quoteD s) y]’ by
 (fs [issuedK_def,formalsE_def,quoteD_def,enc_def] >> gvs [] >> Cases_on ‘vs’ >> gvs [enc_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [formalsE_def,quoteD_def,enc_def] generatedShapeN]) >>
 drule_all structural_graphF >> strip_tac >> drule_all makerLinkO >> strip_tac >>
 fs [linkO_def] >> metis_tac [alignedCounterN,makerSourceO,distinctO]
QED
Definition alignedRowsO_def:
 alignedRowsO p r d ⇔ ∃checks.
 zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedK (linkO p r d) p) checks ∧
 EVERY (alignedK (linkO p r d)) checks
End
Theorem publicIssueO:
 publicO src=SOME p ∧ specOnline p s r d ⇒
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d ∧
 ∃checks. zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedK (linkO p r d) p) checks
Proof
 strip_tac >> drule publicWFO >> strip_tac >>
 mp_tac (Q.SPECL [‘linkO p r d’,‘p’,‘s’] driverK) >>
 simp [linkO_def,linkJ_def] >> metis_tac []
QED
Theorem publicCloseO:
 publicO src=SOME p ∧ specOnline p s r d ∧ alignedRowsO p r d ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k) ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d
Proof
 simp [alignedRowsO_def] >> strip_tac >> drule_all publicIssueO >> simp [] >>
 ‘(linkO p r d).rawH=r ∧ (linkO p r d).whyH=d’ by simp [linkO_def,linkJ_def] >>
 metis_tac [graphK]
QED
val _=export_theory();
