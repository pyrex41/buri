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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; open NamesMTheory; val _=new_theory "SlotsM";
(* The site map supplies the policy from the annotated residual header.
   Edge keys, quote payloads and view metadata are not expressions. *)
Definition slotM_def:
 slotM z site i b = Local z (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var z) b))
End
Definition lowerM_def:
 (lowerM name fresh xs (Lam site (SOME i) a) =
  if fresh site then
    let z=markerM name (i::xs) in slotM z site i (lowerM name fresh (i::z::xs) a)
  else Lam site (SOME i) (lowerM name fresh (i::xs) a)) ∧
 (lowerM name fresh xs (More a b) = More (lowerM name fresh xs a) (lowerM name fresh xs b)) ∧
 (lowerM name fresh xs (IfK g a b) = IfK (lowerM name fresh xs g) (lowerM name fresh xs a) (lowerM name fresh xs b)) ∧
 (lowerM name fresh xs (SeqK a b) = SeqK (lowerM name fresh xs a) (lowerM name fresh xs b)) ∧
 (lowerM name fresh xs (Invoke a b) = Invoke (lowerM name fresh xs a) (lowerM name fresh xs b)) ∧
 (lowerM name fresh xs (Named i a) = Named i (lowerM name fresh xs a)) ∧
 (lowerM name fresh xs (Prim p a) = Prim p (lowerM name fresh xs a)) ∧
 (lowerM name fresh xs (Edge i a) = Edge i (lowerM name fresh xs a)) ∧
 (lowerM name fresh xs (View a) = View (lowerM name fresh xs a)) ∧
 (lowerM name fresh xs a = a)
End
Definition withinM_def:
 withinM xs e ⇔ ∀v. MEM v (used e) ⇒ MEM v xs
End
Theorem scopedBodyM:
 withinM xs (Lam site (SOME i) b) ⇒ withinM (i::xs) b ∧ withinM (i::z::xs) b
Proof simp [withinM_def,used_def,MEM_FILTER] >> metis_tac []
QED
Theorem noMarkerM:
 distinctM name ∧ withinM xs (Lam site (SOME i) b) ⇒
 markerM name (i::xs) ≠ i ∧ ¬MEM (markerM name (i::xs)) (used b)
Proof
 strip_tac >> drule scopedBodyM >> simp [withinM_def] >>
 drule markerM_fresh >> disch_then (qspec_then ‘i::xs’ mp_tac) >> simp [] >> metis_tac []
QED
Theorem filterM:
 ¬MEM z vs ⇒ FILTER (λi. i ≠ z) vs = vs
Proof Induct_on ‘vs’ >> simp [] >> metis_tac []
QED
Theorem slotUsedM:
 ¬MEM z (used b) ⇒ used (slotM z site i b) = used (Lam site (SOME i) b)
Proof
 simp [slotM_def,used_def] >> rw [] >> simp [] >> irule filterM >> simp [MEM_FILTER]
QED
Theorem lowerUsedM:
 distinctM name ⇒ ∀e xs. withinM xs e ⇒ used (lowerM name fresh xs e)=used e
Proof
 strip_tac >> Induct >> simp [lowerM_def,used_def] >>
 TRY (rpt strip_tac >> fs [withinM_def,used_def,MEM_APPEND] >> metis_tac []) >>
 Cases >> simp [lowerM_def,used_def] >> rpt strip_tac >> drule scopedBodyM >> strip_tac >>
 drule_all noMarkerM >> strip_tac >> rw [] >> simp [used_def] >>
 irule EQ_TRANS >> qexists_tac ‘used (Lam n (SOME x) (lowerM name fresh (x::markerM name (x::xs)::xs) e))’ >>
 conj_tac >- (irule slotUsedM >> metis_tac []) >> simp [used_def] >> metis_tac []
QED
Theorem freshAlignmentM:
 surfaceM F e (Lam site (SOME i) a) ∧ capturesM xs e ∧
 distinctM name ∧ fresh site ∧ withinM outerVars (Lam site (SOME i) b) ∧
 lowerK k (i::xs) (Sym 9::ps) F y a
  (lowerM name fresh (i::markerM name (i::outerVars)::outerVars) b) P ⇒
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a)
  (lowerM name fresh outerVars (Lam site (SOME i) b)) (absJ (Sym i) P)
Proof
 strip_tac >> drule_all noMarkerM >> strip_tac >>
 simp [lowerM_def,slotM_def] >> irule lowerK_fresh >>
 drule captureWitnessM >> strip_tac >> drule scopedBodyM >> strip_tac >>
 metis_tac [lowerUsedM]
QED
Theorem closedUsedM:
 surfaceM F e b ∧ withinM xs b ∧ ¬capturesM xs e ⇒ used b=[]
Proof
 simp [withinM_def] >> strip_tac >> drule captureWitnessM >> strip_tac >>
 Cases_on ‘used b’ >> fs [] >> metis_tac [MEM]
QED
Theorem sharedAlignmentM:
 surfaceM F e (Lam site (SOME i) a) ∧ withinM xs (Lam site (SOME i) a) ∧ ¬capturesM xs e ∧
 distinctM name ∧ ¬fresh site ∧ withinM [] (Lam site (SOME i) b) ∧
 lowerK k (i::xs) (Sym 9::ps) F y a (lowerM name fresh (i::outerVars) b) P ⇒
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a)
  (lowerM name fresh outerVars (Lam site (SOME i) b)) (absJ (Sym i) P)
Proof
 strip_tac >> drule_all closedUsedM >> strip_tac >>
 ‘withinM outerVars (Lam site (SOME i) b)’ by (fs [withinM_def] >> metis_tac []) >>
 ‘used (Lam site (SOME i) b)=[]’ by (fs [withinM_def] >> metis_tac [MEM, list_CASES]) >>
 drule lowerUsedM >> disch_then (qspecl_then [‘fresh’,‘Lam site (SOME i) b’,‘outerVars’] mp_tac) >>
 simp [lowerM_def] >> strip_tac >> irule lowerK_shared >> simp []
QED
Theorem slotLookupM:
 z ≠ i ∧ ¬MEM z (used b) ⇒
 ∀w r. visibleJ b
 ((i,w)::captures (SOME i) (SeqK (Var z) b) ((z,Num 0)::r))
 ((i,w)::captures (SOME i) b r)
Proof
 strip_tac >> rpt gen_tac >> irule (Q.INST [‘site’|->‘0’] slot_visibleJ) >> simp [visibleJ_def,used_def,MEM_FILTER] >> rpt strip_tac >> metis_tac [filtered_slot,optionTheory.SOME_11]
QED
val _=export_theory();
