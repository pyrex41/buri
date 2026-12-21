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
val _=new_theory "DecodeM";
Inductive beforeM:
[~var:] beforeM idx site fresh sh fr F (Sym x) (Var x)
[~lit:] beforeM idx site fresh sh fr F (enc [Sym 8;v]) (Lit v)
[~lam:] beforeM idx site fresh sh fr F a b ⇒
 beforeM idx site fresh sh fr F (enc [Sym 167;headerM (if fresh (site (Cell u v)) then fr else sh) (Cell u v);Sym x;a])
 (Lam (site (Cell u v)) (SOME x) b)
[~if:] beforeM idx site fresh sh fr F g h ∧ beforeM idx site fresh sh fr F a b ∧ beforeM idx site fresh sh fr F c d ⇒
 beforeM idx site fresh sh fr F (enc [Sym 15;g;a;c]) (IfK h b d)
[~seq:] beforeM idx site fresh sh fr F a b ∧ beforeM idx site fresh sh fr F c d ⇒ beforeM idx site fresh sh fr F (enc [Sym 134;a;c]) (SeqK b d)
[~apply:] beforeM idx site fresh sh fr F a b ∧ beforeM idx site fresh sh fr F c d ⇒ beforeM idx site fresh sh fr F (enc [Sym 126;a;c]) (Invoke b d)
[~prim:] opn ≠ SetK ∧ opn ≠ ValueK ∧ beforeM idx site fresh sh fr T args b ⇒ beforeM idx site fresh sh fr F (Cell (Sym (tagM opn)) args) (Prim opn b)
[~edge:] beforeM idx site fresh sh fr T args b ⇒ beforeM idx site fresh sh fr F (enc [Sym 39;key;args;why]) (Edge (idx key) b)
[~view:] beforeM idx site fresh sh fr F a b ⇒ beforeM idx site fresh sh fr F (enc [Sym 38;p;a]) (View b)
[~nil:] beforeM idx site fresh sh fr T Nil (Lit Nil)
[~cons:] beforeM idx site fresh sh fr F a b ∧ beforeM idx site fresh sh fr T c d ⇒ beforeM idx site fresh sh fr T (Cell a c) (More b d)
End
Inductive afterM:
[~var:] afterM idx F (Sym x) (Var x)
[~lit:] afterM idx F (enc [Sym 8;v]) (Lit v)
[~lam:] afterM idx F a b ⇒ afterM idx F (enc [Sym 42;Sym x;a]) (Lam site (SOME x) b)
[~slot:] afterM idx F a b ⇒ afterM idx F (enc [Sym 900;Sym z;a]) (Local z (Lit (Num 0)) b)
[~if:] afterM idx F g h ∧ afterM idx F a b ∧ afterM idx F c d ⇒
 afterM idx F (enc [Sym 15;g;a;c]) (IfK h b d)
[~seq:] afterM idx F a b ∧ afterM idx F c d ⇒ afterM idx F (enc [Sym 134;a;c]) (SeqK b d)
[~apply:] afterM idx F a b ∧ afterM idx F c d ⇒ afterM idx F (enc [Sym 126;a;c]) (Invoke b d)
[~prim:] opn ≠ SetK ∧ opn ≠ ValueK ∧ afterM idx T args b ⇒ afterM idx F (Cell (Sym (tagM opn)) args) (Prim opn b)
[~edge:] afterM idx T args b ⇒ afterM idx F (enc [Sym 39;key;args;why]) (Edge (idx key) b)
[~view:] afterM idx F a b ⇒ afterM idx F (enc [Sym 38;p;a]) (View b)
[~nil:] afterM idx T Nil (Lit Nil)
[~cons:] afterM idx F a b ∧ afterM idx T c d ⇒ afterM idx T (Cell a c) (More b d)
End

Theorem primReadM:
 opn ≠ SetK ∧ opn ≠ ValueK ∧ afterM idx T args b ∧ j=tagM opn ⇒
 afterM idx F (Cell (Sym j) args) (Prim opn b)
Proof simp [afterM_rules]
QED
Theorem correspondenceM:
 ∀m a b. beforeM idx site fresh sh fr m a b ⇒
 ∀name xs. sh ≠ fr ⇒ afterM idx m (wireLowerM name fr m a xs) (lowerM name fresh xs b)
Proof
 ho_match_mp_tac beforeM_ind >> rpt strip_tac >>
 simp [enc_def,wireLowerM_def,readM,lowerM_def] >> TRY (Cases_on ‘opn’ >> fs [tagM_def,wireLowerM_def]) >> rw [slotM_def] >> fs [] >> simp [SIMP_RULE std_ss [enc_def,tagM_def] afterM_rules] >> irule primReadM >> simp [tagM_def]
QED
Theorem frontendM:
 beforeM idx site fresh sh fr F a b ∧ sh ≠ fr ∧ distinctM name ∧ withinM xs b ⇒
 afterM idx F (wireLowerM name fr F a xs) (lowerM name fresh xs b) ∧
 used (lowerM name fresh xs b) = used b
Proof metis_tac [correspondenceM,lowerUsedM]
QED
val _=export_theory();
