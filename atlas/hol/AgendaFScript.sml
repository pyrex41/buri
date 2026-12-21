open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;
open GenerateTheory KeySoundTheory Dispatch5Theory AllocationKeysTheory Work5Theory
 InvertTheory OriginDTheory SourceDTheory LexicalTheory GatherITheory SiteITheory
 HelpersETheory RulesETheory TotalETheory;

open ScopeETheory DriveETheory AgendaTheory IssuedTheory LocalShapeTheory pred_setTheory;
val _=new_theory "AgendaF";
Definition rowsF_def:
 rowsF ds = MAP (λ(i,ns,a). rowD (Sym i) ns a) ds
End
Theorem encodeF[simp]:
 ∀ds. enc (rowsF ds) = tableI ds
Proof Induct >> simp [rowsF_def,enc_def,tableI_def] >>
 fs [rowsF_def] >> gen_tac >> PairCases_on ‘h’ >> simp [tableI_def,enc_def]
QED
Definition domainF_def:
 domainF p = {(k,h) | HelpersE$legal (signaturesE (defsE p)) k ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) h}
End
Definition pathF_def:
 pathF p k h = if LENGTH h < LENGTH (rowsF (defsE p)) then k::h else []
End
Theorem startF:
 specWF p ⇒ (rootKey s,[]) ∈ domainF p
Proof
 rw [specWF_def,domainF_def,rootKey_def,legal_def] >>
 ‘MEM (Sym 2,LENGTH [i;j]) (signaturesE ds)’ by (irule signatureE >> simp [] >> metis_tac []) >>
 qexists_tac ‘[s;Nil]’ >> simp [holds_any,REWRITE_RULE [quoteD_def] holds_literal,enc_def] >> fs [decodeE]
QED
Theorem inputF:
 specWF p ∧ (k,h) ∈ domainF p ⇒
 ∃i ps e. k = enc [Sym i;enc ps] ∧ specLegalRow p (i,ps) (pathF p k h) e
Proof
 rw [specWF_def,domainF_def] >> fs [decodeE] >>
 ‘EVERY (HelpersE$legal (signaturesE ds)) (pathF (tableI ds) k h)’ by rw [pathF_def,decodeE] >>
 qpat_x_assum ‘HelpersE$legal _ k’ (strip_assume_tac o REWRITE_RULE [legal_def]) >>
 qpat_x_assum ‘MEM _ (signaturesE _)’ (strip_assume_tac o REWRITE_RULE [signaturesE_def,MEM_MAP]) >>
 PairCases_on ‘y’ >> gvs [decodeE] >>
 ‘ALOOKUP ds y0 = SOME (y1,y2)’ by metis_tac [ALOOKUP_ALL_DISTINCT_MEM] >>
 res_tac >> gvs [unpack5] >>
 qexists_tac ‘y2’ >> simp [specLegalRow_def,formalsE_def,decodeE] >> metis_tac []
QED
Theorem selectF:
 ∀ds. ALOOKUP ds i = SOME (formalsE vs,e) ∧ LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ∧
 deriveE F e (formalsE vs) (enc ps) h (enc [Sym i]) y c ⇒
 acalls [F;F;F;T;T;F] [tableI ds;enc [Sym i;enc ps];h]
 (item (enc [Sym i;enc ps]) (enc (prune ps (MAP Sym vs))) y c)
Proof
 Induct >> simp [] >> gen_tac >> PairCases_on ‘h'’ >> simp [tableI_def] >>
 IF_CASES_TAC >> simp [] >> rpt strip_tac >> gvs []
 >- (irule select_firstS >> conj_tac
    >- (simp [formalsE_def] >> irule AllocationKeysTheory.params_ok >> metis_tac [LENGTH_MAP])
    >> drule replay_valid >> simp [emitE_def])
 >> irule select_nextS >> metis_tac []
QED

Definition goodF_def:
 goodF p k h (v,y,c,xs) ⇔
 acalls [F;F;F;T;T;F] [p;k;enc (pathF p k h)] (item k v y c) ∧
 scan F y xs ∧ EVERY (HelpersE$bounded (signaturesE (defsE p)) (pathF p k h)) xs ∧
 ∃i ps e. k = enc [Sym i;enc ps] ∧ specLegalRow p (i,ps) (pathF p k h) e ∧
 deriveE F e (paramsE p i) (enc ps) (enc (pathF p k h)) (enc [Sym i]) y c
End
Theorem rowF:
 specWF p ∧ (k,h) ∈ domainF p ⇒ ∃z. goodF p k h z
Proof
 strip_tac >> drule_all inputF >> strip_tac >> gvs [] >>
 drule_all row_witnessE >> strip_tac >>
 drule_all legal_inputE >> strip_tac >>
 qexists_tac ‘(enc (prune ps (MAP Sym vs)),r,d,edges)’ >> simp [goodF_def] >>
 conj_tac
 >- (‘tableI (defsE p) = p’ by (fs [specWF_def] >> simp [decodeE]) >>
     ‘ALOOKUP (defsE p) i = SOME (formalsE vs,e)’ by (fs [specLegalRow_def,paramsE_def] >> gvs []) >>
     fs [] >> drule_all selectF >> simp [])
 >> metis_tac []
QED
Definition resultF_def:
 resultF p k h = @z. goodF p k h z
End
Definition formF_def: formF p k h = FST (resultF p k h)
End
Definition bodyF_def: bodyF p k h = FST (SND (resultF p k h))
End
Definition proofF_def: proofF p k h = FST (SND (SND (resultF p k h)))
End
Definition nextF_def:
 nextF p k h = if (k,h) ∈ domainF p then SND (SND (SND (resultF p k h))) else []
End
Theorem chosenF:
 specWF p ∧ (k,h) ∈ domainF p ⇒
 goodF p k h (formF p k h,bodyF p k h,proofF p k h,nextF p k h)
Proof
 strip_tac >> simp [formF_def,bodyF_def,proofF_def,nextF_def,pairTheory.PAIR] >>
 simp [resultF_def] >> SELECT_ELIM_TAC >> metis_tac [rowF]
QED
Theorem edgeF:
 specWF p ∧ MEM x (nextF p k h) ⇒
 (x,k::h) ∈ domainF p ∧
 (LENGTH (rowsF (defsE p)) ≤ LENGTH h ⇒ MEM x (MAP (UNCURRY canonical) (signaturesE (defsE p))))
Proof
 Cases_on ‘(k,h) ∈ domainF p’ >> simp [Once nextF_def] >>
 strip_tac >> drule_all chosenF >> simp [goodF_def,EVERY_MEM] >>
 strip_tac >> fs [nextF_def] >> res_tac >> fs [bounded_def,domainF_def,pathF_def] >>
 rw [] >> fs []
QED
Theorem localF:
 specWF p ⇒ local5 (rowsF (defsE p)) (nextF p) (domainF p) (formF p) (bodyF p) (proofF p)
Proof
 strip_tac >> simp [local5_def,closed_def] >> conj_tac >- metis_tac [edgeF] >>
 rpt strip_tac >> drule_all chosenF >> simp [goodF_def] >>
 ‘tableI (defsE p) = p’ by (fs [specWF_def] >> simp [decodeE]) >>
 rw [pathF_def,enc_def] >> fs [pathF_def,enc_def]
QED
Definition specFrontier_def:
 specFrontier p s =
 IMAGE FST (tree (nextF p) (LENGTH (rowsF (defsE p))) (rootKey s) []) ∪
 set (MAP (UNCURRY canonical) (signaturesE (defsE p)))
End
Inductive reachesF:
[~initial:] reachesF p s (rootKey s) []
[~child:] reachesF p s k h ∧ MEM x (nextF p k h) ⇒ reachesF p s x (k::h)
End
Definition specReachable_def:
 specReachable p s k ⇔ ∃h. reachesF p s k h
End
Theorem reaches_domainF:
 specWF p ⇒ ∀k h. reachesF p s k h ⇒ (k,h) ∈ domainF p
Proof strip_tac >> ho_match_mp_tac reachesF_ind >> metis_tac [startF,edgeF]
QED
Theorem coverF:
 specWF p ⇒ ∀k h. reachesF p s k h ⇒
 (k,h) ∈ tree (nextF p) (LENGTH (rowsF (defsE p))) (rootKey s) [] ∨
 (LENGTH (rowsF (defsE p)) ≤ LENGTH h ∧ MEM k (MAP (UNCURRY canonical) (signaturesE (defsE p))))
Proof
 strip_tac >> ho_match_mp_tac reachesF_ind >> conj_tac >- simp [root] >>
 rpt gen_tac >> strip_tac >> Cases_on ‘LENGTH h < LENGTH (rowsF (defsE p))’
 >- (disj1_tac >> irule inside >> simp [] >> fs [])
 >> TRY decide_tac >> disj2_tac >> drule_all edgeF >> simp [] >> rpt strip_tac >> fs [] >> decide_tac
QED
Theorem frontier_complete:
 ∀p s. specWF p ⇒ FINITE (specFrontier p s) ∧ (∀k. specReachable p s k ⇒ k ∈ specFrontier p s)
Proof
 simp [specFrontier_def,tree_finite,specReachable_def,PULL_EXISTS] >>
 rpt strip_tac >> drule_all coverF >> metis_tac [pairTheory.FST]
QED
Theorem exact_visitF:
 local5 p next a f g d ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ⇒
 ∃out. (∀z. acalls [F;F;F;F;F] [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs5 d out]) ∧
 visit next [(rootKey s,[])] [] out ∧ set out ⊆ a ∧ ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (next k h) ⊆ set (MAP FST out)
Proof
 strip_tac >>
 ‘∃out. visit next [(rootKey s,[])] [] out’ by
 (irule termination >> qexistsl_tac [‘LENGTH p’,‘set (MAP (UNCURRY canonical) sigs)’] >>
  fs [frontier_keys_def] >> metis_tac []) >>
 ‘set out ⊆ a’ by
  (‘closed next a’ by fs [local5_def] >> drule Work5Theory.reachable_rows >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
   simp [INSERT_SUBSET]) >>
 qexists_tac ‘out’ >> imp_res_tac visit_closed >> fs [INSERT_SUBSET] >>
 ‘acalls [F;F;F;F;F] [enc p;s] (enc [rootKey s;recordsD f g out;certs5 d out])’ by
 (irule Work5Theory.w_main_run >> irule Work5Theory.run_start >> qexists_tac ‘records5 f g d out’ >>
  reverse conj_tac >- metis_tac [Work5Theory.work_bundle,Work5Theory.finish_bundle] >>
  drule Work5Theory.w_visit_run >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
  simp [records5_def,INSERT_SUBSET,tasks_def,enc_def]) >>
 metis_tac [Work5Theory.w_unique_call]
QED
Theorem bundleF:
 specWF p ⇒ ∃out.
 (∀r d. specOnline p s r d ⇔ r = recordsD (formF p) (bodyF p) out ∧ d = certs5 (proofF p) out) ∧
 visit (nextF p) [(rootKey s,[])] [] out ∧ set out ⊆ domainF p ∧ ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (nextF p k h) ⊆ set (MAP FST out)
Proof
 strip_tac >>
 ‘frontier_keys (rowsF (defsE p)) (nextF p) (signaturesE (defsE p))’ by
 (simp [frontier_keys_def] >> metis_tac [edgeF]) >>
 ‘(rootKey s,[]) ∈ domainF p’ by metis_tac [startF] >>
 drule localF >> strip_tac >> drule_all exact_visitF >> strip_tac >>
 ‘enc (rowsF (defsE p)) = p’ by (fs [specWF_def] >> simp [decodeE]) >>
 qexists_tac ‘out’ >> qpat_x_assum ‘∀z. acalls _ _ z ⇔ _’ mp_tac >> asm_simp_tac std_ss [] >> strip_tac >> simp [specOnline_def]
QED
Theorem current_driver_productivity:
 ∀p s. specWF p ⇒ ∃r d. specOnline p s r d
Proof metis_tac [bundleF]
QED

Definition specStart_def:
 specStart (p:datum) s = ([(rootKey s,[]:datum list)],[]:(datum # datum list) list)
End
Inductive specStep:
[~skip:] MEM k (MAP FST done) ⇒ specStep p ((k,h)::todo,done) (todo,done)
[~expand:] ¬MEM k (MAP FST done) ⇒
 specStep p ((k,h)::todo,done) (children (nextF p) k h ++ todo,(k,h)::done)
End
Definition specInv_def:
 specInv p s (todo,done) ⇔
 ALL_DISTINCT (MAP FST done) ∧
 EVERY (UNCURRY (reachesF p s)) (todo ++ done) ∧
 MEM (rootKey s) (MAP FST (todo ++ done)) ∧
 ∀k h. MEM (k,h) done ⇒ set (nextF p k h) ⊆ set (MAP FST (todo ++ done))
End
Theorem worklist_preserves_invariant:
 ∀p s. specWF p ⇒ specInv p s (specStart p s) ∧ (∀a b. specInv p s a ∧ specStep p a b ⇒ specInv p s b)
Proof
 rpt gen_tac >> strip_tac >> conj_tac
 >- simp [specInv_def,specStart_def,reachesF_initial] >>
 rpt gen_tac >> strip_tac >> qpat_x_assum ‘specStep _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [specStep_cases]) >>
 gvs [specInv_def,SUBSET_DEF] >>
 TRY (metis_tac [] >> NO_TAC) >> rpt conj_tac >>
 TRY (simp [children_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> metis_tac [reachesF_child] >> NO_TAC) >>
 rpt strip_tac >> gvs [] >> metis_tac []
QED
Theorem scan_uniqueF:
 scan F y xs ∧ scan F y ys ⇒ xs=ys
Proof
 strip_tac >> ‘pushes Nil xs Nil = pushes Nil ys Nil’ suffices_by simp [pushes_injE] >>
 metis_tac [collect_exactE]
QED
Theorem execution_edgesF:
 specWF p ∧ (k,h) ∈ domainF p ⇒
 (∀xs. (∃v y c. acalls [F;F;F;T;T;F] [p;k;enc (pathF p k h)] (item k v y c) ∧
 acalls [F;F;T;F;F] [y;Cell k (enc h);Nil] (pushes (Cell k (enc h)) xs Nil)) ⇔ xs = nextF p k h)
Proof
 strip_tac >> drule_all chosenF >> simp [goodF_def] >> strip_tac >>
 gen_tac >> eq_tac >> strip_tac
 >- (‘item k v y c = item k (formF p k h) (bodyF p k h) (proofF p k h)’ by
     (irule Work5Theory.w_unique_call >> metis_tac []) >> fs [item_def] >> metis_tac [collect_exactE,pushes_injE])
 >> metis_tac [collect_exactE]
QED
Definition specUniqueTargets_def:
 specUniqueTargets r d ⇔ ∃rs. r = bodiesI rs ∧ d = proofsI rs ∧ ALL_DISTINCT (MAP FST rs) ∧
 ∀k v y c. MEM (k,v,y,c) rs ⇒ ∃xs. scan F y xs ∧ set xs ⊆ set (MAP FST rs)
End
Definition specSitesResolved_def:
 specSitesResolved p r d ⇔ specTotalOrigins p r d ∧ specInjectiveAcrossKeys p r d
End
Definition specEntry_def:
 specEntry p s r d ⇔ ∃out. r = recordsD (formF p) (bodyF p) out ∧ d = certs5 (proofF p) out ∧
 MEM (rootKey s,[]) out ∧ ∀k h. MEM (k,h) out ⇒
 goodF p k h (formF p k h,bodyF p k h,proofF p k h,nextF p k h)
End
Definition tuplesF_def:
 tuplesF p out = MAP (λ(k,h). (k,formF p k h,bodyF p k h,proofF p k h)) out
End
Theorem tuplesF:
 ∀out. bodiesI (tuplesF p out) = recordsD (formF p) (bodyF p) out ∧
 proofsI (tuplesF p out) = certs5 (proofF p) out ∧ MAP FST (tuplesF p out) = MAP FST out
Proof
 Induct >> simp [tuplesF_def,bodiesI_def,proofsI_def,recordsD_def,certs5_def,enc_def] >>
 gen_tac >> PairCases_on ‘h’ >> fs [tuplesF_def,bodiesI_def,proofsI_def,recordsD_def,certs5_def,enc_def]
QED
Theorem visit_keepsF:
 ∀todo ds out. visit next todo ds out ⇒ set ds ⊆ set out
Proof ho_match_mp_tac visit_ind >> simp [INSERT_SUBSET] >> metis_tac []
QED
Theorem visit_entryF:
 visit next [(k,[])] [] out ⇒ MEM (k,[]) out
Proof
 simp [Once visit_cases] >> strip_tac >> drule visit_keepsF >> simp [INSERT_SUBSET]
QED
Theorem structural_graphF:
 ∀p s r d. specWF p ∧ specOnline p s r d ⇒
 specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d
Proof
 rpt strip_tac
 >- (mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
     fs [specUniqueTargets_def,SUBSET_DEF] >>
     qexists_tac ‘tuplesF p out’ >> simp [tuplesF] >>
     rpt gen_tac >> simp [tuplesF_def,Once MEM_MAP,PULL_EXISTS] >>
     gen_tac >> PairCases_on ‘y'’ >> simp [] >> strip_tac >> gvs [] >>
     qexists_tac ‘nextF p k y'1’ >> ‘(k,y'1) ∈ domainF p’ by metis_tac [] >> drule_all chosenF >> simp [goodF_def] >> metis_tac [])
 >- metis_tac [specSitesResolved_def,site_mapping_complete]
 >> mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
 fs [specEntry_def,SUBSET_DEF] >> qexists_tac ‘out’ >> metis_tac [visit_entryF,chosenF]
QED
val _=export_theory();


