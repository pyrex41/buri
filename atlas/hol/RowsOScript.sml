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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; open BoundaryLTheory AgendaTheory pred_setTheory NamesMTheory WalkMTheory ValidMTheory AccumMTheory SlotsMTheory; open InvariantNTheory ProvenanceNTheory; open PublicOTheory LiveMTheory; open ExecOTheory RegistryDTheory WireMTheory; open LinkOTheory;val _=new_theory "RowsO";
Inductive wireO:
[~var:] wireO F (Sym i)
[~lit:] wireO F (enc [Sym 8;v])
[~view:] wireO F (enc [Sym 38;pat;Sym i])
[~perform:] wireO F a ⇒ wireO F (enc [Sym 43;a])
[~branch:] wireO F g ∧ wireO F a ∧ wireO F b ⇒ wireO F (enc [Sym 15;g;a;b])
[~call:] wireO T args ⇒ wireO F (Cell (Sym 5) (Cell (Sym i) args))
[~edge:] wireO T args ⇒ wireO F (enc [Sym 39;key;args;why])
[~nil:] wireO T Nil
[~cons:] wireO F a ∧ wireO T args ⇒ wireO T (Cell a args)
End
Theorem decodeO:
 ∀m e. wireO m e ⇒ ∀path vs. readO dst lab (if m then ArgsO else NodeO) path vs e = emitL lab m e
Proof
 ho_match_mp_tac wireO_ind >> rpt strip_tac >> fs [emitL_def,enc_def] >>
 rpt (CHANGED_TAC (simp [Once readO_def,makeO_def,unsymJ_def]))
QED
Theorem sourceWireO:
 ∀m e. plainL xs m e ⇒ wireO m e
Proof
 ho_match_mp_tac (Q.SPEC ‘xs’ plainL_ind) >> metis_tac [wireO_rules]
QED
Theorem pruneWireO:
 ∀vals qs. LIST_REL literalOnlyE vals qs ∧ wireO T (enc vals) ⇒ wireO T (enc (prune qs vals))
Proof
 Induct >> Cases_on ‘qs’ >> simp [enc_def,prune_def] >> rpt strip_tac >>
 qpat_x_assum ‘wireO _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [wireO_cases]) >>
 gvs [] >> Cases_on ‘staticD h’ >> simp [enc_def] >> metis_tac [wireO_rules]
QED
Theorem issuedWireO:
 ∀m e ns pats h path y c P. proofK k m e ns pats h path y c P ⇒
 ∀xs ps vs. ns=formalsE xs ∧ pats=enc ps ∧ LENGTH xs=LENGTH ps ∧
 LIST_REL holds ps vs ∧ plainL xs m e ⇒ wireO m y
Proof
 ho_match_mp_tac (Q.SPEC ‘k’ proofK_ind) >> rpt conj_tac >> rpt strip_tac >>
 qpat_x_assum ‘plainL _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def] o ONCE_REWRITE_RULE [plainL_cases]) >>
 gvs [] >> TRY (metis_tac [wireO_rules]) >| [
 drule_all lookupL >> simp [emitVarJ_def,quoteD_def,enc_def] >> metis_tac [REWRITE_RULE [enc_def] wireO_rules],
 fs [orderedEdgeE_def,edgeD_def] >> gvs [] >> metis_tac [pruneWireO,wireO_rules]]
QED
Definition simpleO_def:
 simpleO p ((key,v,y,c),P) ⇔ ∀i xs e ps.
 key=enc [Sym i;enc ps] ∧ ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒ plainL xs F e
End
Theorem readyO:
 issuedK k p row ∧ simpleO p row ⇒ readyL sourceO (targetO r) p r row
Proof
 PairCases_on ‘row’ >> simp [issuedK_def,simpleO_def,readyL_def] >> rpt strip_tac >>
 fs [specLegalRow_def] >> gvs [enc_def] >>
 TRY (metis_tac []) >>
 simp [sourceO_def,frontL_def,targetO_def,backL_def] >>
 irule (SIMP_RULE (srw_ss()) [] (Q.SPEC ‘F’ decodeO)) >>
 metis_tac [issuedWireO,sourceWireO]
QED
Theorem plainRowO:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧ MEM row checks ∧
 issuedK (linkO p r d) p row ∧ simpleO p row ⇒ alignedK (linkO p r d) row
Proof
 simp [linkO_def] >> metis_tac [oneRowL,readyO]
QED
Definition coveredO_def:
 coveredO p row ⇔ simpleO p row ∨
 ∃i s z c P x y. row=((enc [Sym i;enc [quoteD s]],Nil,z,c),P) ∧
 ALOOKUP (defsE p) i=SOME (formalsE [x],enc [Sym 167;Sym 902;Sym y;syntaxN (Sym x) y]) ∧ x ≠ y
End
Theorem coveredRowO:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧ MEM row checks ∧
 issuedK (linkO p r d) p row ∧ coveredO p row ⇒ alignedK (linkO p r d) row
Proof
 simp [coveredO_def] >> rpt strip_tac
 >- metis_tac [plainRowO] >>
 gvs [] >> ‘MEM (enc [Sym i;enc [quoteD s']],Nil,z,c) (MAP FST checks)’ by (simp [MEM_MAP] >> qexists_tac ‘((enc [Sym i;enc [quoteD s']],Nil,z,c),P)’ >> simp []) >>
 metis_tac [makerO]
QED
Theorem remainingO:
 publicO src=SOME p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧
 EVERY (issuedK (linkO p r d) p) checks ⇒
 (EVERY (alignedK (linkO p r d)) checks ⇔
 EVERY (alignedK (linkO p r d)) (FILTER (λrow. ¬coveredO p row) checks))
Proof
 simp [EVERY_MEM,MEM_FILTER] >> metis_tac [coveredRowO,publicWFO]
QED
Theorem plainGraphO:
 publicO src=SOME p ∧ specOnline p s r d ∧
 (∀i xs e. ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒ plainL xs F e) ⇒
 alignedRowsO p r d ∧ (let k=linkO p r d in closedBound k.srcH k.dstH (netH k) ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)
Proof
 strip_tac >> ‘alignedRowsO p r d’ suffices_by metis_tac [publicCloseO] >>
 drule_all publicIssueO >> strip_tac >> simp [alignedRowsO_def] >>
 qexists_tac ‘checks’ >> simp [] >> simp [EVERY_MEM] >> rpt strip_tac >>
 ‘simpleO p e’ by (PairCases_on ‘e’ >> simp [simpleO_def] >> metis_tac []) >>
 fs [EVERY_MEM] >> metis_tac [publicWFO,plainRowO]
QED
val _=export_theory();
