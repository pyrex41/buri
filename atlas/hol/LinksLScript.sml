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
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; val _=new_theory "LinksL";
Definition reachL_def:
 reachL k m y ⇔ ∃rs es. zipG k.rawH k.whyH=SOME rs ∧ scan m y es ∧
 ∀a. MEM a es ⇒ MEM a (MAP FST rs)
End
Theorem completeL:
 specWF p ∧ specOnline p s k.rawH k.whyH ∧
 zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ MEM ((key,v,y,c),P) checks ⇒
 reachL k F y ∧ MEM (key,v,y,c) (MAP FST checks) ∧ ALL_DISTINCT (MAP FST (MAP FST checks))
Proof
 strip_tac >> drule_all universal_rowsG >> strip_tac >> gvs [] >>
 ‘MEM (key,v,y,c) (MAP FST checks)’ by (simp [MEM_MAP] >> qexists_tac ‘((key,v,y,c),P)’ >> simp []) >>
 simp [reachL_def] >> res_tac >> fs [pred_setTheory.SUBSET_DEF] >> metis_tac []
QED
Theorem retainedL:
 ∀vals qs es. LIST_REL literalOnlyE vals qs ∧ scan T (enc (prune qs vals)) es ⇒ scan T (enc vals) es
Proof
 Induct >> Cases_on ‘qs’ >> simp [enc_def,prune_def,literalOnlyE_def] >>
 rpt gen_tac >> Cases_on ‘staticD h’ >> simp [] >> rpt strip_tac
 >- (fs [staticD_def,quoteD_def] >> gvs [] >> metis_tac [scan_cons,scan_quote,APPEND_NIL]) >>
 qpat_x_assum ‘scan _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >> gvs [enc_def] >> metis_tac [scan_cons]
QED
Theorem edgeL:
 reachL k F (edgeD (Sym i) qs vals why) ∧ LIST_REL literalOnlyE vals qs ⇒
 reachL k T (enc vals) ∧ ∃rs. zipG k.rawH k.whyH=SOME rs ∧ MEM (enc [Sym i;enc qs]) (MAP FST rs)
Proof
 simp [reachL_def,edgeD_def,enc_def] >> rpt strip_tac >>
 qpat_x_assum ‘scan _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >>
 gvs [] >> metis_tac [retainedL,enc_def]
QED
Theorem routingL:
 specWF p ∧ specOnline p s r d ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) h ∧
 reachL (linkJ f g p r d) F (edgeD (Sym i) qs vals why) ∧ LIST_REL literalOnlyE vals qs ⇒
 reachL (linkJ f g p r d) T (enc vals) ∧ alignCallK (linkJ f g p r d) (enc h) i qs
Proof
 strip_tac >> drule_all edgeL >> strip_tac >> simp [alignCallK_def] >>
 ‘LENGTH vals=LENGTH qs’ by metis_tac [LIST_REL_LENGTH] >>
 fs [linkJ_def] >> drule_all edge_readyJ >> simp [] >> metis_tac []
QED
Theorem splitL:
 reachL k T (Cell x xs) ⇒ reachL k F x ∧ reachL k T xs
Proof
 simp [reachL_def] >> strip_tac >>
 qpat_x_assum ‘scan _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >>
 gvs [MEM_APPEND] >> metis_tac []
QED
Theorem effectL:
 reachL k F (enc [Sym 43;y]) ⇒ reachL k F y
Proof
 simp [reachL_def,enc_def] >> strip_tac >>
 qpat_x_assum ‘scan F _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >>
 gvs [] >> qpat_x_assum ‘scan T _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >>
 gvs [MEM_APPEND] >> metis_tac []
QED
Definition emitL_def:
 (emitL lab T Nil = Lit Nil) ∧
 (emitL lab T (Cell a b) = More (emitL lab F a) (emitL lab T b)) ∧
 (emitL lab F (Sym i) = Var i) ∧
 (emitL lab F (Cell (Sym 8) (Cell v Nil)) = Lit v) ∧
 (emitL lab F (Cell (Sym 38) (Cell pat (Cell a Nil))) = emitL lab F a) ∧
 (emitL lab F (Cell (Sym 43) (Cell a Nil)) = Prim PerformK (More (emitL lab F a) (Lit Nil))) ∧
 (emitL lab F (Cell (Sym 15) (Cell g (Cell a (Cell b Nil)))) = IfK (emitL lab F g) (emitL lab F a) (emitL lab F b)) ∧
 (emitL lab F (Cell (Sym 5) (Cell (Sym i) args)) = Named i (emitL lab T args)) ∧
 (emitL lab F (Cell (Sym 39) (Cell key (Cell args (Cell why Nil)))) = Named (lab key) (emitL lab T args))
End
Definition frontL_def:
 frontL (i:num) e = emitL (λkey. 0) F e
End
Definition backL_def:
 backL lab (key:datum) y = emitL lab F y
End
Theorem vectorL:
 ∀xs. emitL lab T (enc xs) = spine5 (MAP (emitL lab F) xs)
Proof Induct >> simp [emitL_def,spine5_def,enc_def]
QED
Theorem keptL:
 ∀qs vals. LIST_REL literalOnlyE vals qs ⇒
 MAP (emitL lab F) (prune qs vals) = prune qs (MAP (emitL lab F) vals) ∧
 ∀j. MEM j (used (spine5 (MAP (emitL lab F) vals))) ⇒ MEM j (used (spine5 (prune qs (MAP (emitL lab F) vals))))
Proof
 Induct >> Cases_on ‘vals’ >> simp [prune_def,spine5_def,used_def] >>
 rpt gen_tac >> Cases_on ‘staticD h'’ >> simp [prune_def,literalOnlyE_def,used_def,spine5_def] >>
 rpt strip_tac >> gvs [literalOnlyE_def] >> res_tac >>
 fs [staticD_def,quoteD_def] >> gvs [emitL_def,used_def] >> metis_tac []
QED
Theorem lookupL:
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ MEM i xs ∧
 acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ⇒ emitVarJ i y (emitL lab F y)
Proof
 strip_tac >> drule_all bindingJ >> strip_tac >>
 drule RulesETheory.alookup_run >> strip_tac >> ‘y=y'’ by metis_tac [Work5Theory.w_unique_call] >>
 fs [variableOKJ_def] >> rpt strip_tac >> gvs [emitVarJ_def,emitL_def,quoteD_def,enc_def]
QED
Theorem branchL:
 reachL k F (enc [Sym 15;g;a;b]) ⇒ reachL k F g ∧ reachL k F a ∧ reachL k F b
Proof
 strip_tac >> ‘reachL k T (enc [g;a;b])’ by
 (fs [reachL_def,enc_def] >> qpat_x_assum ‘scan _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >>
 gvs [] >> metis_tac []) >> fs [enc_def] >> metis_tac [splitL]
QED
Inductive plainL:
[~var:] MEM i xs ⇒ plainL xs F (Sym i)
[~lit:] plainL xs F (enc [Sym 8;v])
[~perform:] plainL xs F a ⇒ plainL xs F (enc [Sym 43;a])
[~branch:] plainL xs F g ∧ plainL xs F a ∧ plainL xs F b ⇒ plainL xs F (enc [Sym 15;g;a;b])
[~call:] plainL xs T args ⇒ plainL xs F (Cell (Sym 5) (Cell (Sym i) args))
[~nil:] plainL xs T Nil
[~cons:] plainL xs F a ∧ plainL xs T args ⇒ plainL xs T (Cell a args)
End
Definition kL_def:
 kL p r d = linkJ frontL backL p r d
End
Theorem enterL:
 specWF p ∧ specOnline p s r d ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧
 reachL (linkJ src dst p r d) F y ∧ orderedEdgeE (Sym i) raw y ∧
 (reachL (linkJ src dst p r d) T raw ⇒ lowerK (linkJ src dst p r d) xs ps T raw a (emitL (labelsJ r) T raw) P) ⇒
 lowerK (linkJ src dst p r d) xs ps F y (Named i a) (emitL (labelsJ r) F y)
 (routeK (linkJ src dst p r d) (enc hist) (Sym i) raw y P)
Proof
 simp [orderedEdgeE_def,kL_def] >> rpt strip_tac >> gvs [] >>
 drule_all routingL >> strip_tac >> res_tac >>
 drule keptL >> disch_then (qspec_then ‘labelsJ r’ strip_assume_tac) >>
 ‘LENGTH xs'=LENGTH ps'’ by metis_tac [LIST_REL_LENGTH] >>
 fs [vectorL] >>
 drule_all lowerK_enter >> disch_then (qspec_then ‘why’ mp_tac) >>
 simp [linkJ_def,edgeD_def,enc_def,emitL_def,vectorL]
QED
Theorem litReachL:
 reachL k m y ⇒ reachL k F (enc [Sym 8;z])
Proof simp [reachL_def,enc_def] >> strip_tac >> simp [] >> qexists_tac ‘[]’ >> simp [scan_quote]
QED
val pickT = SIMP_RULE (srw_ss()) [] (Q.INST [‘pick’|->‘T’] (SPEC_ALL lowerK_select));
val pickF = SIMP_RULE (srw_ss()) [] (Q.INST [‘pick’|->‘F’] (SPEC_ALL lowerK_select));
Theorem generationL:
 specWF p ∧ specOnline p s r d ⇒
 ∀m e ns pats h path y c P. proofK (linkJ src dst p r d) m e ns pats h path y c P ⇒
 ∀xs ps vs hist. ns=formalsE xs ∧ pats=enc ps ∧ h=enc hist ∧
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧
 plainL xs m e ∧ reachL (linkJ src dst p r d) m y ⇒
 lowerK (linkJ src dst p r d) xs ps m y (emitL (λkey. 0) m e) (emitL (labelsJ r) m y) P
Proof
 strip_tac >> ho_match_mp_tac (Q.SPEC ‘linkJ src dst p r d’ proofK_ind) >> rpt conj_tac >>
 rpt strip_tac >>
 qpat_x_assum ‘plainL _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def] o ONCE_REWRITE_RULE [plainL_cases]) >>
 gvs [] >> simp [emitL_def,enc_def] >| [
 simp [REWRITE_RULE [enc_def] lowerK_quote],
 (irule lowerK_var >> metis_tac [lookupL]),
 (irule (REWRITE_RULE [enc_def] lowerK_perform) >> metis_tac [effectL]),
 (irule pickT >> fs [prove(“emitL lab F (enc [Sym 8;v]) = Lit v”,simp [emitL_def,enc_def])] >> metis_tac [litReachL]),
 (irule pickF >> fs [prove(“emitL lab F (enc [Sym 8;v]) = Lit v”,simp [emitL_def,enc_def])] >> metis_tac [litReachL]),
 (irule (REWRITE_RULE [enc_def] lowerK_branch) >> drule branchL >> metis_tac []),
 (irule enterL >> metis_tac []),
 simp [lowerK_nil], (irule lowerK_cons >> drule splitL >> metis_tac [])]
QED
Theorem exactL:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME recs ∧ MEM (key,v,y,c) recs ⇒
 ALOOKUP (dstJ g r) (labelsJ r key)=SOME (formJ v,g (labelsJ r) key y)
Proof
 strip_tac >> drule_all structural_graphF >> simp [specUniqueTargets_def] >>
 strip_tac >> gvs [zip_exactG] >> irule targetJ >> metis_tac []
QED
Theorem reduceL:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc ps],enc (prune ps (MAP Sym xs)),y,c) recs ∧
 ALOOKUP (defsE p) i=SOME (formalsE xs,e) ∧ LENGTH xs=LENGTH ps ⇒
 (alignedK (linkJ f g p r d) ((enc [Sym i;enc ps],enc (prune ps (MAP Sym xs)),y,c),P) ⇔
 lowerK (linkJ f g p r d) xs ps F y (f i e) (g (labelsJ r) (enc [Sym i;enc ps]) y) P)
Proof
 strip_tac >> drule_all exactL >> disch_then (qspec_then ‘g’ mp_tac) >>
 simp [prunedJ] >> strip_tac >>
 ‘ALOOKUP (srcJ f p) i=SOME (xs,f i e)’ by (simp [srcJ_def] >> irule sourceJ >> simp []) >> simp [alignedK_def,linkJ_def]
QED
Definition programL_def:
 programL p ⇔ ∀i xs e. ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒ plainL xs F e
End
(* Agreement only on this source body and this emitted residual. *)
Definition readyL_def:
 readyL src dst p r ((key,v,y,c),P) ⇔ ∀i xs e ps.
 key=enc [Sym i;enc ps] ∧ ALOOKUP (defsE p) i=SOME (formalsE xs,e) ⇒
 plainL xs F e ∧ src i e=frontL i e ∧ dst (labelsJ r) key y=backL (labelsJ r) key y
End
Theorem oneRowL:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧ MEM row checks ∧
 issuedK (linkJ src dst p r d) p row ∧ readyL src dst p r row ⇒
 alignedK (linkJ src dst p r d) row
Proof
 strip_tac >> PairCases_on ‘row’ >>
 ‘(linkJ src dst p r d).rawH=r ∧ (linkJ src dst p r d).whyH=d’ by simp [kL_def,linkJ_def] >>
 ‘specOnline p s (linkJ src dst p r d).rawH (linkJ src dst p r d).whyH ∧ zipG (linkJ src dst p r d).rawH (linkJ src dst p r d).whyH=SOME (MAP FST checks)’ by simp [] >> drule_all completeL >>
 simp [] >> strip_tac >>
 fs [issuedK_def,readyL_def,specLegalRow_def] >> gvs [] >>
 drule_all reduceL >> disch_then (qspecl_then [‘dst’,‘src’,‘row4’] mp_tac) >>
 disch_then (fn th => REWRITE_TAC [th]) >>
 res_tac >> fs [frontL_def,backL_def] >>
 mp_tac (Q.INST [‘src’|->‘src’,‘dst’|->‘dst’,‘s’|->‘s’,‘p’|->‘p’,‘r’|->‘r’,‘d’|->‘d’] generationL) >> simp [] >>
 disch_then (qspecl_then [‘F’,‘e’,‘formalsE vs’,‘enc ps’,‘enc h’,‘enc [Sym i]’,‘row2’,‘row3’,‘row4’] mp_tac) >> simp [] >> metis_tac []
QED
Theorem remainingL:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME (MAP FST checks) ∧
 EVERY (issuedK (linkJ src dst p r d) p) checks ⇒
 (EVERY (alignedK (linkJ src dst p r d)) checks ⇔
  EVERY (alignedK (linkJ src dst p r d)) (FILTER (λrow. ¬readyL src dst p r row) checks))
Proof
 simp [EVERY_MEM,MEM_FILTER] >> metis_tac [oneRowL]
QED
Theorem alignmentL:
 specWF p ∧ specOnline p s r d ∧ programL p ∧ zipG r d=SOME (MAP FST checks) ∧
 EVERY (issuedK (kL p r d) p) checks ⇒ EVERY (alignedK (kL p r d)) checks
Proof
 simp [EVERY_MEM,kL_def] >> rpt strip_tac >> res_tac >>
 ‘readyL frontL backL p r e’ by (PairCases_on ‘e’ >> fs [readyL_def,programL_def] >> metis_tac []) >>
 metis_tac [oneRowL]
QED
Theorem closedL:
 ∀p s r d. specWF p ∧ specOnline p s r d ∧ programL p ⇒
 let k=kL p r d in
 closedBound k.srcH k.dstH (netH k) ∧ specUniqueTargets r d ∧
 specSitesResolved p r d ∧ specEntry p s r d ∧
 ∃checks. zipG r d=SOME (MAP FST checks) ∧ EVERY (issuedK k p) checks ∧
 EVERY (alignedK k) checks ∧ EVERY (localK k) checks
Proof
 rpt gen_tac >> strip_tac >> BETA_TAC >>
 mp_tac (Q.SPECL [‘kL p r d’,‘p’,‘s’] driverK) >>
 ‘(kL p r d).rawH=r ∧ (kL p r d).whyH=d’ by simp [kL_def,linkJ_def] >>
 simp [] >> strip_tac >> drule_all alignmentL >> strip_tac >>
 metis_tac [dischargeK]
QED
val _=export_theory();
