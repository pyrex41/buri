open alistTheory;
val decodeRows32=prove(
 “∀ws. MAP splitJ (argsK (recordsD (formF p) (bodyF p) ws)) =
 MAP (λ(k,h). (k,formF p k h,bodyF p k h)) ws”,
 Induct >> simp [recordsD_def,argsK_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [recordsD_def,argsK_def,splitJ_def,rowD_def,enc_def]);
val lookup32=prove(
 “ALL_DISTINCT (MAP FST ws) ∧ MEM (k,h) ws ⇒
 ALOOKUP (MAP splitJ (argsK (recordsD (formF p) (bodyF p) ws))) k =
 SOME (formF p k h,bodyF p k h)”,
 simp [decodeRows32] >> strip_tac >> irule ALOOKUP_ALL_DISTINCT_MEM >>
 conj_tac >- (simp [MAP_MAP_o] >> ‘FST ∘ (λ(k,h). (k,formF p k h,bodyF p k h)) = FST’ by
 (simp [FUN_EQ_THM,pairTheory.FORALL_PROD]) >> simp []) >>
 simp [MEM_MAP] >> qexists_tac ‘(k,h)’ >> simp []);
open Work5Theory;
val (walkRules,walkInd,walkCases)=Hol_reln ‘
 (∀r ds. walk32 r [] ds ds) ∧
 (∀r k h todo ds out. MEM k (MAP FST ds) ∧ walk32 r todo ds out ⇒
 walk32 r ((k,h)::todo) ds out) ∧
 (∀r k h todo ds out v y more.
 ¬MEM k (MAP FST ds) ∧ ALOOKUP (MAP splitJ (argsK r)) k=SOME (v,y) ∧
 acalls [F;F;T;F;F] [y;Cell k (enc h);tasks todo] (tasks more) ∧
 walk32 r more ((k,h)::ds) out ⇒ walk32 r ((k,h)::todo) ds out)’;
val walkSim=prove(
 “specWF p ⇒ ∀todo ds out. visit (nextF p) todo ds out ⇒
 ALL_DISTINCT (MAP FST out) ∧ set out ⊆ domainF p ⇒
 set ds ⊆ set out ∧ walk32 (recordsD (formF p) (bodyF p) out) todo ds out”,
 strip_tac >> ho_match_mp_tac visit_ind >> simp [INSERT_SUBSET] >> rpt strip_tac >> fs []
 >- metis_tac [walkRules]
 >- metis_tac [walkRules] >>
 ‘(k,h) ∈ domainF p’ by metis_tac [SUBSET_DEF] >>
 drule_all chosenF >> simp [goodF_def] >> strip_tac >>
 irule (last (CONJUNCTS walkRules)) >>
 conj_tac >- simp [] >> qexistsl_tac [‘children (nextF p) k h ++ todo’,‘formF p k h’,‘bodyF p k h’] >>
 simp [] >> metis_tac [lookup32,w_collect_run]);
val auto32=Define ‘auto32 p s r d ⇔ ∃hist ws.
 walk32 r [(rootKey s,[])] [] hist ∧
 MAP (λ(k,v,y). (k,ALOOKUP hist k)) (MAP splitJ (argsK r)) =
 MAP (λ(k,h). (k,SOME h)) ws ∧ verify32 p s r d ws’;
val recover32=prove(
 “ALL_DISTINCT (MAP FST ws) ⇒
 MAP (λ(k,v,y). (k,ALOOKUP ws k)) (MAP splitJ (argsK (recordsD (formF p) (bodyF p) ws))) =
 MAP (λ(k,h). (k,SOME h)) ws”,
 strip_tac >> PURE_REWRITE_TAC [decodeRows32] >> simp [MAP_MAP_o] >> irule MAP_CONG >> simp [] >>
 gen_tac >> PairCases_on ‘x’ >> simp [] >> metis_tac [ALOOKUP_ALL_DISTINCT_MEM]);
val autoFull=prove(
 “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒ auto32 p s r d”,
 rpt strip_tac >> ‘specWF p’ by fs [allocationWF_def] >>
 mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
 fs [] >> gvs [auto32] >> qexistsl_tac [‘out’,‘out’] >>
 conj_tac >- metis_tac [walkSim] >>
 conj_tac >- metis_tac [recover32] >>
 simp [verifyEq,tape32,closed32,EVERY_MEM] >> metis_tac [visit_entryF,SUBSET_DEF]);
val autoSound=prove(
 “∀p s r d. allocationWF p ∧ auto32 p s r d ⇒ specCheck p s r d”,
 simp [auto32] >> metis_tac [verifySpec]);
