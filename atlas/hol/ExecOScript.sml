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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; open BoundaryLTheory AgendaTheory pred_setTheory NamesMTheory WalkMTheory ValidMTheory AccumMTheory SlotsMTheory; open InvariantNTheory ProvenanceNTheory; open PublicOTheory LiveMTheory; val _=new_theory "ExecO";
Definition arityO_def:
 arityO ds f n ⇔ case ALOOKUP ds f of NONE => F | SOME (vs,b) => LENGTH vs=n
End
Theorem arityEqO:
 arityO ds f n ⇔ arityM ds f n
Proof simp [arityO_def,arityM_def] >> Cases_on ‘ALOOKUP ds f’ >> simp [] >> Cases_on ‘x’ >> simp []
QED
Definition checkO_def:
 (checkO ds vs T Nil = T) ∧
 (checkO ds vs T (Cell a b) = (checkO ds vs F a ∧ checkO ds vs T b)) ∧
 (checkO ds vs F (Sym i) = MEM i vs) ∧
 (checkO ds vs F (Cell (Sym 8) (Cell v Nil)) = T) ∧
 (checkO ds vs F (Cell (Sym 42) (Cell (Sym i) (Cell a Nil))) = checkO ds (i::vs) F a) ∧
 (checkO ds vs F (Cell (Sym 5) (Cell (Sym f) a)) = (arityO ds f (LENGTH (argsK a)) ∧ checkO ds vs T a)) ∧
 (checkO ds vs F (Cell (Sym j) a) = (opArityM j (LENGTH (argsK a)) ∧ checkO ds vs T a)) ∧
 (checkO ds vs m a = F)
End
Theorem checkCompleteO:
 ∀vs m a. validM ds vs m a ⇒ checkO ds vs m a
Proof
 ho_match_mp_tac (Q.SPEC ‘ds’ validM_ind) >> simp [checkO_def,enc_def,arityEqO] >>
 rpt strip_tac >> drule opSafeO >> simp []
QED
Theorem checkSoundO:
 ∀ds vs m a. checkO ds vs m a ⇒ validM ds vs m a
Proof
 ho_match_mp_tac checkO_ind >> rpt conj_tac >> rpt gen_tac >>
 rpt strip_tac >> qpat_x_assum ‘checkO _ _ _ _’ (mp_tac o SIMP_RULE (srw_ss()) [Once checkO_def,arityEqO]) >>
 simp [REWRITE_RULE [enc_def] validM_rules] >> rpt strip_tac >> gvs [REWRITE_RULE [enc_def] validM_rules] >>
 pop_assum mp_tac >> rpt (IF_CASES_TAC >> simp []) >> rpt (CASE_TAC >> simp []) >> rpt strip_tac >> gvs [REWRITE_RULE [enc_def] validM_rules]
QED
Definition validateO_def:
 validateO ds ⇔ arityO ds 2 2 ∧ ALL_DISTINCT (MAP FST ds) ∧
 EVERY (λ(f,vs,e). ALL_DISTINCT vs ∧ checkO ds vs F e) ds
End
Theorem validationO:
 validateO ds ⇔ acceptedM ds
Proof
 ‘∀vs m a. checkO ds vs m a ⇔ validM ds vs m a’ by metis_tac [checkSoundO,checkCompleteO] >>
 simp [validateO_def,acceptedM_def,arityEqO]
QED
(* 903..908 are let, ls, b, c, e and fifth. Input lists use the Shen proper-list convention. *)
Definition tailO_def:
 (tailO 0 x=x) ∧ (tailO (SUC n) x=enc [Sym 20;tailO n x])
End
Definition listO_def:
 (listO []=enc [Sym 8;Nil]) ∧ (listO (x::xs)=enc [Sym 7;x;listO xs])
End
Definition sugarO_def:
 (sugarO (Sym 8) orig args=Cell (Sym 8) orig) ∧
 (sugarO (Sym 903) orig (Cell v (Cell a (Cell b Nil))) =
   enc [Sym 126;enc [Sym 42;v;b];a]) ∧
 (sugarO (Sym 904) orig args=listO (argsK args)) ∧
 (sugarO (Sym j) orig (Cell x Nil)=
  if 905 ≤ j ∧ j ≤ 908 then enc [Sym 19;tailO (j-904) x]
  else enc [Sym j;x]) ∧
 (sugarO h orig args=Cell h args)
End
Definition expandO_def:
 (expandO T (Cell a b)=Cell (expandO F a) (expandO T b)) ∧
 (expandO F (Cell h args)=sugarO h args (expandO T args)) ∧
 (expandO m x=x)
End
Definition normalizeO_def:
 normalizeO (src:(num # num list # datum) list) = MAP (λ(f,vs,b). (f,vs,expandO F b)) src
End
Definition frontendO_def:
 frontendO site sh fr src =
 let p=normalizeO src in if validateO p then SOME (tableI (emitM site (MAP FST p) sh fr p 0 [])) else NONE
End
Theorem correspondenceO:
 frontendO site sh fr src=SOME p ⇔
 acceptedM (normalizeO src) ∧ p=tableI (programM site sh fr (normalizeO src))
Proof simp [frontendO_def,validationO] >> metis_tac [sourceCorrespondenceM]
QED
Theorem frontendWFO:
 distinctM site ∧ frontendO site sh fr src=SOME p ⇒ specWF p
Proof simp [correspondenceO] >> metis_tac [classifiedO]
QED
Theorem noBadO:
 distinctM site ∧ sh ≠ fr ⇒ frontendO site sh fr src ≠ SOME (sourceL sh)
Proof simp [frontendO_def,validationO] >> rw [] >> metis_tac [impossibleImageN]
QED
Definition siteO_def:
 siteO (n:num) = 2000 + 3*n
End
Definition slotO_def:
 slotO (n:num) = 2001 + 3*n
End
Theorem distinctO:
 distinctM siteO ∧ distinctM slotO ∧ ∀i j. siteO i ≠ slotO j
Proof simp [distinctM_def,siteO_def,slotO_def] >> rpt strip_tac >> Cases_on ‘i ≤ j’ >> decide_tac
QED
Definition publicO_def:
 publicO src = frontendO siteO (Sym 901) (Sym 902) src
End
Theorem publicWFO:
 publicO src=SOME p ⇒ specWF p ∧ p ≠ sourceL (Sym 901)
Proof
 simp [publicO_def] >> strip_tac >> conj_tac >- metis_tac [frontendWFO,distinctO] >>
 CCONTR_TAC >> gvs [] >>
 mp_tac (Q.INST [‘site’|->‘siteO’,‘sh’|->‘Sym 901’,‘fr’|->‘Sym 902’,‘src’|->‘src’] noBadO) >> simp [distinctO]
QED
Theorem publicRunsO:
 publicO src=SOME p ⇒
 ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d
Proof
 strip_tac >> drule publicWFO >> strip_tac >>
 mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
 metis_tac [structural_graphF]
QED
val _=export_theory();
