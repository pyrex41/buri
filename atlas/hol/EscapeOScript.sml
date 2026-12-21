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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; open BoundaryLTheory AgendaTheory pred_setTheory NamesMTheory WalkMTheory ValidMTheory AccumMTheory SlotsMTheory; open InvariantNTheory ProvenanceNTheory; open PublicOTheory LiveMTheory; open ExecOTheory RegistryDTheory WireMTheory; open LinkOTheory;open RowsOTheory LiveOTheory; val _=new_theory "EscapeO";
Theorem keptBindingO:
 ∀xs vs. LENGTH xs=LENGTH vs ∧ ALOOKUP (ZIP (xs,vs)) i=SOME v ⇒ MEM i xs
Proof Induct >> Cases_on ‘vs’ >> simp [ALOOKUP_def] >> rw [] >> metis_tac []
QED
Theorem keptVarO:
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ MEM i xs ∧ emitVarJ i y b ∧
 acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ∧ MEM j (used b) ⇒ MEM j (prune ps xs)
Proof
 strip_tac >> drule_all bindingJ >> strip_tac >>
 drule RulesETheory.alookup_run >> strip_tac >> ‘y=y'’ by metis_tac [Work5Theory.w_unique_call] >>
 fs [variableOKJ_def,emitVarJ_def] >> rpt strip_tac >> gvs [enc_def,quoteD_def,used_def] >> metis_tac [keptBindingO,same_width,LIST_REL_LENGTH]
QED
Theorem liveVarsO:
 ∀xs ps m y a b P. lowerK k xs ps m y a b P ⇒ ∀vs j.
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ MEM j (used b) ⇒ MEM j (prune ps xs)
Proof
 ho_match_mp_tac (Q.SPEC ‘k’ lowerK_ind) >> rpt conj_tac >> rpt gen_tac >>
 simp [used_def,MEM_FILTER] >> rpt strip_tac >> fs [opwireK_def] >> gvs [used_def] >>
 TRY (metis_tac [keptVarO,pruneUsesN]) >>
 first_x_assum (qspec_then ‘Nil::vs’ mp_tac) >> simp [holds_any,prune_def,staticD_def] >> metis_tac []
QED
Theorem liftO:
 lowerK k (i::xs) (Sym 9::ps) F y a b P ∧ LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧
 (∀j. MEM j (prune ps xs) ⇒ MEM j env) ∧
 (∃j. MEM j xs ∧ MEM j (used (Lam site (SOME i) a))) ⇒
 lowerK k xs ps F (enc [Sym 167;hdr;Sym i;y]) (Lam site (SOME i) a)
 (slotM (markerM slotO (i::env)) site i b) (absJ (Sym i) P)
Proof
 strip_tac >> drule liveVarsO >> disch_then (qspec_then ‘Nil::vs’ mp_tac) >>
 simp [holds_any,prune_def,staticD_def] >> strip_tac >>
 ‘¬MEM (markerM slotO (i::env)) (i::env)’ by metis_tac [distinctO,markerM_fresh] >>
 fs [slotM_def] >> metis_tac [lowerK_fresh]
QED
Theorem underO:
 reachL k F (enc [Sym 167;hdr;Sym i;y]) ⇒ reachL k F y
Proof
 strip_tac >> ‘reachL k T (enc [hdr;Sym i;y])’ by
 (fs [reachL_def,enc_def] >> qpat_x_assum ‘scan _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >>
 gvs [] >> metis_tac []) >> fs [enc_def] >> metis_tac [splitL]
QED
Inductive chainO:
[~base:] plainL xs F e ⇒ chainO xs e
[~abs:] chainO (i::xs) e ∧
 (∀path env. ∃j. MEM j xs ∧ j ≠ i ∧ MEM j (used (readO F (λx. 0) NodeO path env e))) ⇒
 chainO xs (enc [Sym 167;Sym 902;Sym i;e])
End
Theorem baseO:
 specWF p ∧ specOnline p s r d ∧ LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧
 proofK (linkO p r d) F e (formalsE xs) (enc ps) (enc hist) path y c P ∧
 plainL xs F e ∧ reachL (linkO p r d) F y ⇒
 lowerK (linkO p r d) xs ps F y (readO F (λx. 0) NodeO path env e)
 (readO T (labelsJ r) NodeO dest outer y) P
Proof
 strip_tac >> ‘wireO F e ∧ wireO F y’ by metis_tac [issuedWireO,sourceWireO] >>
 fs [linkO_def,SIMP_RULE (srw_ss()) [] (Q.SPEC ‘F’ decodeO)] >>
 metis_tac [generationL]
QED
Theorem invertO:
 proofK k F (enc [Sym 167;pol;Sym i;e]) (formalsE xs) (enc ps) h path z d Q ⇒
 ∃y c P. z=enc [Sym 167;quoteD (enc [pol;path]);Sym i;y] ∧ Q=absJ (Sym i) P ∧
 proofK k F e (formalsE (i::xs)) (enc (Sym 9::ps)) h (Cell (Num 0) path) y c P
Proof
 simp [formalsE_def,enc_def] >> disch_then (strip_assume_tac o ONCE_REWRITE_RULE [proofK_cases]) >>
 gvs [enc_def] >> metis_tac []
QED
Theorem chainLowerO:
 specWF p ∧ specOnline p s r d ⇒
 ∀xs e. chainO xs e ⇒ ∀ps vs hist path y c P env dest outer.
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧
 proofK (linkO p r d) F e (formalsE xs) (enc ps) (enc hist) path y c P ∧
 reachL (linkO p r d) F y ∧ (∀j. MEM j (prune ps xs) ⇒ MEM j outer) ⇒
 lowerK (linkO p r d) xs ps F y (readO F (λx. 0) NodeO path env e)
 (readO T (labelsJ r) NodeO dest outer y) P
Proof
 strip_tac >> ho_match_mp_tac chainO_ind >> rpt strip_tac >- metis_tac [baseO] >>
 drule invertO >> strip_tac >> gvs [] >> drule underO >> strip_tac >>
 simp [enc_def,quoteD_def] >>
 rpt (CHANGED_TAC (simp [Once readO_def,policyM_def,unsymJ_def,fieldL_def,argsK_def]))
 >>
 irule (REWRITE_RULE [enc_def] liftO) >> simp [used_def,MEM_FILTER] >> rpt conj_tac >>
 TRY (metis_tac []) >>
 first_x_assum (qspecl_then [‘Sym 9::ps’,‘Nil::vs’,‘hist’,‘Cell (Num 0) path’,‘y'’,‘c'’,‘P'’,‘i::env’,‘Cell (Num 0) dest’,‘i::markerM slotO (i::outer)::outer’] mp_tac) >>
 simp [holds_any,prune_def,staticD_def] >> metis_tac []
QED
Definition chainRowO_def:
 chainRowO p ((key,v,y,c),P) ⇔ ∀i xs e ps.
 key=enc [Sym i;enc ps] ∧ ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒ chainO xs e
End
Theorem alignChainO:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧ MEM row checks ∧
 issuedK (linkO p r d) p row ∧ chainRowO p row ⇒ alignedK (linkO p r d) row
Proof
 strip_tac >> PairCases_on ‘row’ >>
 ‘(linkO p r d).rawH=r ∧ (linkO p r d).whyH=d’ by simp [linkO_def,linkJ_def] >>
 ‘specOnline p s (linkO p r d).rawH (linkO p r d).whyH ∧ zipG (linkO p r d).rawH (linkO p r d).whyH=SOME (MAP FST checks)’ by simp [] >> drule_all completeL >>
 simp [] >> strip_tac >> drule_all structural_graphF >> strip_tac >>
 drule_all paramsRowO >> strip_tac >>
 fs [issuedK_def,chainRowO_def,specLegalRow_def] >> gvs [] >>
 drule_all reduceL >> disch_then (qspecl_then [‘targetO r’,‘sourceO’,‘row4’] mp_tac) >>
 simp [GSYM linkO_def,sourceO_def,targetO_def,prunedJ] >> disch_then (fn th => REWRITE_TAC [th]) >>
 metis_tac [chainLowerO]
QED
Theorem outstandingO:
 publicO src=SOME p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧
 EVERY (issuedK (linkO p r d) p) checks ⇒
 (EVERY (alignedK (linkO p r d)) checks ⇔
 EVERY (alignedK (linkO p r d)) (FILTER (λrow. ¬coveredO p row ∧ ¬chainRowO p row) checks))
Proof
 simp [EVERY_MEM,MEM_FILTER] >> metis_tac [coveredRowO,alignChainO,publicWFO]
QED
Theorem chainGraphO:
 publicO src=SOME p ∧ specOnline p s r d ∧
 (∀i xs e. ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒ chainO xs e) ⇒
 alignedRowsO p r d ∧ (let k=linkO p r d in closedBound k.srcH k.dstH (netH k) ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)
Proof
 strip_tac >> ‘alignedRowsO p r d’ suffices_by metis_tac [publicCloseO] >>
 drule_all publicIssueO >> strip_tac >> simp [alignedRowsO_def] >>
 qexists_tac ‘checks’ >> simp [] >> simp [EVERY_MEM] >> rpt strip_tac >>
 ‘chainRowO p e’ by (PairCases_on ‘e’ >> simp [chainRowO_def] >> metis_tac []) >>
 fs [EVERY_MEM] >> metis_tac [publicWFO,alignChainO]
QED
Theorem chainRunO:
 publicO src=SOME p ∧ (∀i xs e. ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒ chainO xs e) ⇒
 ∀s. ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧ alignedRowsO p r d ∧
 (let k=linkO p r d in closedBound k.srcH k.dstH (netH k) ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)
Proof
 rpt strip_tac >> drule publicRunsO >> disch_then (qspec_then ‘s’ strip_assume_tac) >>
 qexistsl_tac [‘r’,‘d’] >> simp [] >> drule publicWFO >> strip_tac >>
 ‘specOnline p s r d’ by simp [] >> drule_all chainGraphO >> simp []
QED
Theorem escapeRunO:
 ∀s. ∃p r d. publicO [(2,[113;36],enc [Sym 42;Sym 57;Sym 113])]=SOME p ∧
 (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧ alignedRowsO p r d ∧
 (let k=linkO p r d in closedBound k.srcH k.dstH (netH k) ∧
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)
Proof
 ‘publicO [(2,[113;36],enc [Sym 42;Sym 57;Sym 113])]=
 SOME (tableI [(2,formalsE [113;36],enc [Sym 167;Sym 902;Sym 57;Sym 113])])’ by
 simp [public2O,tableI_def,formalsE_def,rowD_def,enc_def] >>
 strip_tac >> qexists_tac ‘tableI [(2,formalsE [113;36],enc [Sym 167;Sym 902;Sym 57;Sym 113])]’ >>
 simp [] >> drule chainRunO >> simp [ALOOKUP_def] >> disch_then match_mp_tac >>
 rpt strip_tac >> gvs [] >> ‘xs=[113;36]’ by metis_tac [formalsJ] >> gvs [] >>
 irule chainO_abs >> simp [readO_def,used_def] >>
 irule chainO_base >> irule plainL_var >> simp []
QED
val _=export_theory();
