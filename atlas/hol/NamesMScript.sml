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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open AllocationIRTheory pred_setTheory; val _=new_theory "NamesM";
Definition distinctM_def:
 distinctM (name:num -> num) ⇔ ∀i j. name i = name j ⇒ i=j
End
(* The first free suffix, starting at the supplied counter. *)
Definition nextM_def:
 nextM name xs i = LEAST j:num. i ≤ j ∧ ¬MEM (name j) xs
End
Theorem availableM:
 distinctM name ⇒ ∃j. i ≤ j ∧ ¬MEM (name j) xs
Proof
 strip_tac >> CCONTR_TAC >> fs [] >>
 qabbrev_tac ‘ys=GENLIST (λn. name (i+n)) (SUC (LENGTH xs))’ >>
 ‘ALL_DISTINCT ys’ by (simp [Abbr‘ys’, ALL_DISTINCT_GENLIST] >> fs [distinctM_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
 ‘set ys SUBSET set xs’ by (simp [Abbr‘ys’,pred_setTheory.SUBSET_DEF,MEM_GENLIST] >> rpt strip_tac >> gvs [] >> metis_tac [LESS_EQ_ADD]) >>
 ‘CARD (set ys) ≤ CARD (set xs)’ by metis_tac [pred_setTheory.CARD_SUBSET,FINITE_LIST_TO_SET] >>
 ‘LENGTH ys ≤ LENGTH xs’ by metis_tac [ALL_DISTINCT_CARD_LIST_TO_SET,CARD_LIST_TO_SET,LESS_EQ_TRANS] >>
 fs [Abbr‘ys’]
QED
Theorem firstM:
 distinctM name ⇒ i ≤ nextM name xs i ∧ ¬MEM (name (nextM name xs i)) xs ∧
 ∀j. i ≤ j ∧ j < nextM name xs i ⇒ MEM (name j) xs
Proof
 strip_tac >> simp [nextM_def] >> numLib.LEAST_ELIM_TAC >> simp [availableM] >> metis_tac []
QED
Theorem stepM:
 distinctM name ⇒ nextM name xs i =
 if MEM (name i) xs then nextM name xs (SUC i) else i
Proof
 strip_tac >>
 mp_tac (Q.INST [‘i’|->‘i’,‘xs’|->‘xs’] firstM) >>
 mp_tac (Q.INST [‘i’|->‘SUC i’,‘xs’|->‘xs’] firstM) >>
 simp [] >> rpt strip_tac >> rw [] >> CCONTR_TAC >>
 fs [] >> metis_tac [LESS_CASES,LESS_OR_EQ,LESS_EQ,LESS_EQ_REFL]
QED
Definition markerM_def:
 markerM name xs = name (nextM name xs 0)
End
Theorem markerM_fresh:
 distinctM name ⇒ ¬MEM (markerM name xs) xs
Proof simp [markerM_def] >> metis_tac [firstM]
QED
Theorem siteM_fresh:
 distinctM name ∧ j=nextM name names i ⇒
 ¬MEM (name j) names ∧ i < SUC j ∧ ∀k. SUC j ≤ k ⇒ name j ≠ name k
Proof strip_tac >> gvs [] >> drule firstM >> disch_then (qspecl_then [‘names’,‘i’] strip_assume_tac) >> fs [distinctM_def] >> rpt strip_tac >> res_tac >> decide_tac
QED
(* Expression/list mode implements n.free-in and n.free-args. *)
Definition freeM_def:
 (freeM v T Nil ⇔ F) ∧
 (freeM v T (Cell a b) ⇔ freeM v F a ∨ freeM v T b) ∧
 (freeM v F (Cell (Sym 8) rest) ⇔ F) ∧
 (freeM v F (Cell (Sym 42) (Cell (Sym x) (Cell a Nil))) ⇔ x ≠ v ∧ freeM v F a) ∧
 (freeM v F (Cell (Sym 5) (Cell f args)) ⇔ freeM v T args) ∧
 (freeM v F (Cell opn args) ⇔ freeM v T args) ∧
 (freeM v F (Sym x) ⇔ v=x)
End
Definition capturesM_def:
 (capturesM [] e ⇔ F) ∧
 (capturesM (x::xs) e ⇔ freeM x F e ∨ capturesM xs e)
End
(* Tag numbers of the embedded online driver. *)
Definition tagM_def:
 (tagM HdK=19n) ∧ (tagM TlK=20) ∧ (tagM PairK=37) ∧ (tagM NumK=58) ∧
 (tagM ConsK=7) ∧ (tagM EqK=17) ∧ (tagM AddK=29) ∧ (tagM SubK=62) ∧
 (tagM MulK=63) ∧ (tagM LtK=16) ∧ (tagM PerformK=43) ∧ (tagM RaiseK=23)
End
Inductive surfaceM:
[~var:] surfaceM F (Sym x) (Var x)
[~lit:] surfaceM F (enc [Sym 8;v]) (Lit v)
[~lam:] surfaceM F a b ⇒ surfaceM F (enc [Sym 42;Sym x;a]) (Lam site (SOME x) b)
[~if:] surfaceM F g h ∧ surfaceM F a b ∧ surfaceM F c d ⇒
 surfaceM F (enc [Sym 15;g;a;c]) (IfK h b d)
[~seq:] surfaceM F a b ∧ surfaceM F c d ⇒ surfaceM F (enc [Sym 134;a;c]) (SeqK b d)
[~apply:] surfaceM F a b ∧ surfaceM F c d ⇒ surfaceM F (enc [Sym 126;a;c]) (Invoke b d)
[~prim:] opn ≠ SetK ∧ opn ≠ ValueK ∧ surfaceM T args b ⇒ surfaceM F (Cell (Sym (tagM opn)) args) (Prim opn b)
[~call:] surfaceM T args b ⇒ surfaceM F (Cell (Sym 5) (Cell (Sym f) args)) (Named f b)
[~nil:] surfaceM T Nil (Lit Nil)
[~cons:] surfaceM F a b ∧ surfaceM T c d ⇒ surfaceM T (Cell a c) (More b d)
End
Theorem lexicalM:
 ∀m e b. surfaceM m e b ⇒ ∀x. freeM x m e ⇔ MEM x (used b)
Proof
 ho_match_mp_tac surfaceM_ind >> simp [freeM_def,enc_def,used_def,MEM_FILTER] >>
 rpt strip_tac >> TRY (Cases_on ‘opn’ >> fs [tagM_def,freeM_def] >> NO_TAC) >> metis_tac []
QED
Theorem captureM:
 ∀env:envK. surfaceM F e (Lam site (SOME x) b) ⇒
 (capturesM (MAP FST env) e ⇔ captures (SOME x) b env ≠ [])
Proof
 Induct >> simp [capturesM_def,captures_def,used_def] >> rpt strip_tac >>
 drule lexicalM >> simp [used_def] >> rw [] >> fs []
QED
Theorem captureWitnessM:
 ∀xs. surfaceM F e b ⇒ (capturesM xs e ⇔ ∃v. MEM v xs ∧ MEM v (used b))
Proof
 Induct >> simp [capturesM_def] >> rpt strip_tac >> drule lexicalM >> metis_tac []
QED
Theorem shadowM:
 surfaceM F e (Lam site (SOME x) b) ⇒ ¬freeM x F e
Proof strip_tac >> drule lexicalM >> simp [used_def,MEM_FILTER]
QED
Theorem nearestM:
 surfaceM F e (Lam site (SOME x) b) ∧ freeM v F e ⇒
 ALOOKUP (captures (SOME x) b ((v,w)::env)) v=SOME w
Proof strip_tac >> drule lexicalM >> disch_then (qspec_then ‘v’ mp_tac) >> simp [captures_def,used_def,ALOOKUP_def] >> rw []
QED
Theorem sourceAllocationM:
 surfaceM F e (Lam (ids path) (SOME x) b) ⇒
 closeK (ids path) (SOME x) b env w =
 allocate ids (if capturesM (MAP FST env) e then Fresh path else Shared path)
 (SOME x,b,captures (SOME x) b env) w
Proof
 strip_tac >> drule captureM >> strip_tac >> simp [] >> rw [] >> metis_tac [captured_site,closed_site]
QED
val _=export_theory();
