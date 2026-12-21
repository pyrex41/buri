val target=Parse.Term [QUOTE (List.nth(String.fields (fn c=>c= #"|") (List.nth(String.tokens (fn c=>c= #"\n") (TextIO.inputAll(TextIO.openIn "targets-o.txt")),26)),2))];
val _=if null(free_vars target) then () else raise Fail "unbound";
val gen27= ‘∀m e ns pats h path y c P. proofK (linkO p r d) m e ns pats h path y c P ⇒
 ∀xs ps vs hist env dest outer.
 ns=formalsE xs ∧ pats=enc ps ∧ h=enc hist ∧
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧
 checkedM (Sym 901) (Sym 902) m e ∧
 (if m then ∃args. e=enc args ∧ EVERY (scopedI (defsE p) xs) args else scopedI (defsE p) xs e) ∧
 reachL (linkO p r d) m y ∧ (∀j. MEM j (prune ps xs) ⇒ MEM j outer) ⇒
 lowerK (linkO p r d) xs ps m y
 (readO F (λx. 0) (if m then ArgsO else NodeO) path env e)
 (readO T (labelsJ r) (if m then ArgsO else NodeO) dest outer y) P ∧
 (m ⇒ ∀vals qs. y=enc vals ∧ LIST_REL literalOnlyE vals qs ⇒
 ∃bs. lowerK (linkO p r d) xs ps T y (readO F (λx. 0) ArgsO path env e) (spine5 bs) P ∧
 readO T (labelsJ r) ArgsO dest outer (enc (prune qs vals))=spine5 (prune qs bs) ∧
 (∀j. MEM j (used (spine5 bs)) ⇒ MEM j (used (spine5 (prune qs bs)))))’;
val start27= rpt gen_tac >> strip_tac >> drule publicWFO >> strip_tac >>
 ‘alignedRowsO p r d’ suffices_by metis_tac [publicCloseO];
val row27=drule_all publicIssueO >> strip_tac >> simp [alignedRowsO_def] >>
 qexists_tac ‘checks’ >> simp [] >> fs [EVERY_MEM] >> rpt strip_tac >>
 rename1 ‘MEM row checks’ >> ‘issuedK (linkO p r d) p row’ by metis_tac [] >>
 PairCases_on ‘row’ >>
 ‘(linkO p r d).rawH=r ∧ (linkO p r d).whyH=d’ by simp [linkO_def,linkJ_def] >>
 ‘specOnline p s (linkO p r d).rawH (linkO p r d).whyH ∧ zipG (linkO p r d).rawH (linkO p r d).whyH=SOME (MAP FST checks)’ by simp [] >> drule_all completeL >>
 simp [] >> strip_tac >> drule_all paramsRowO >> strip_tac >>
 qpat_x_assum ‘issuedK _ _ _’ (strip_assume_tac o REWRITE_RULE [issuedK_def,specLegalRow_def]) >> gvs [] >>
 drule_all reduceL >> disch_then (qspecl_then [‘targetO r’,‘sourceO’,‘row4’] mp_tac) >>
 simp [GSYM linkO_def,sourceO_def,targetO_def,prunedJ] >> disch_then (fn th => REWRITE_TAC [th]);
val admission27=prove(“publicO src=SOME p ∧ specWF p ∧
 ALOOKUP (defsE p) i=SOME (formalsE vs,e) ⇒
 checkedM (Sym 901) (Sym 902) F e ∧ scopedI (defsE p) vs e”,
 strip_tac >> ‘MEM (i,formalsE vs,e) (defsE p)’ by metis_tac [ALOOKUP_MEM] >>
 conj_tac >- (fs [publicO_def,correspondenceO] >> gvs [] >>
  mp_tac (Q.INST [‘site’|->‘siteO’,‘sh’|->‘Sym 901’,‘fr’|->‘Sym 902’,‘ds’|->‘normalizeO src’] acceptedAllocationM) >> simp [distinctO,EVERY_MEM] >> metis_tac [rowM_def]) >>
 fs [specWF_def] >> gvs [] >> res_tac >> gvs [] >> fs [formalsE_def] >>
 metis_tac [formalsE_def,formalsJ]);
val finish27=row27 >> drule_all admission27 >> strip_tac >>
 qpat_x_assum ‘∀m e ns pats h path y c P. _’ (qspecl_then [‘F’,‘e’,‘formalsE vs’,‘enc ps’,‘enc h’,‘enc [Sym i]’,‘row2’,‘row3’,‘row4’] mp_tac) >>
 simp [EVERY_MEM] >> disch_then (qspecl_then [‘vs’,‘seed’,‘[]’,‘Nil’,‘prune ps vs’] mp_tac) >> fs [EVERY_MEM];
val dec= rpt (CHANGED_TAC (simp [Once readO_def,makeO_def,policyM_def,fieldL_def,argsK_def,unsymJ_def]));
val invScope= qpat_x_assum ‘scopedI _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def] o ONCE_REWRITE_RULE [scopedI_cases]) >> gvs [];
val invCheck=qpat_x_assum ‘checkedM _ _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [enc_def,closureM_def] o ONCE_REWRITE_RULE [checkedM_cases]) >> gvs [];
val first27=[simp [enc_def] >> dec >> simp [REWRITE_RULE [enc_def] lowerK_quote],
 invScope >> dec >> irule lowerK_var >> simp [] >> drule_all lookupL >> disch_then (qspec_then ‘labelsJ r’ mp_tac) >> simp [emitVarJ_def,quoteD_def,enc_def] >> rpt strip_tac >> gvs [] >> dec >> metis_tac [],
 ALL_TAC,ALL_TAC,ALL_TAC,ALL_TAC,ALL_TAC,ALL_TAC,ALL_TAC,
 dec >> simp [lowerK_nil],ALL_TAC];
val ih27= rpt (qpat_x_assum ‘∀xs vs env dest outer. _’ (strip_assume_tac o Q.SPECL [‘xs’,‘vs’])) >> fs [];
val effect27= fs [enc_def] >> invScope >> invCheck >> invCheck >> dec >> irule (REWRITE_RULE [enc_def] lowerK_perform) >> drule (REWRITE_RULE [enc_def] effectL) >> strip_tac >> ih27;
val selT=SIMP_RULE (srw_ss()) [] (Q.INST [‘pick’|->‘T’] (SPEC_ALL lowerK_select));
val selF=SIMP_RULE (srw_ss()) [] (Q.INST [‘pick’|->‘F’] (SPEC_ALL lowerK_select));
val branch27=fs [enc_def] >> invScope >> invCheck >> invCheck >> invCheck >> invCheck >> dec;
val yes27=branch27 >> irule selT >> ih27;
val no27=branch27 >> irule selF >> ih27;
val open27=branch27 >> irule (REWRITE_RULE [enc_def] lowerK_branch) >> drule (REWRITE_RULE [enc_def] branchL) >> strip_tac >> ih27;
val select27= qpat_x_assum ‘∀env dest outer. _ ⇒ lowerK _ _ _ _ (Cell _ _) _ _ _’ (qspecl_then [‘env’,‘Nil’,‘outer’] mp_tac) >>
 drule litReachL >> simp [enc_def] >> dec >> metis_tac [];
val lamb27=fs [enc_def] >> invScope >> invCheck >> drule (REWRITE_RULE [enc_def] underO) >> strip_tac >>
 qpat_x_assum ‘∀xs vs env dest outer. _’ (qspecl_then [‘i::xs’,‘Sym 9::ps’,‘Nil::vs’] mp_tac) >>
 simp [formalsE_def,enc_def,prune_def,staticD_def,holds_any] >> strip_tac >>
 IF_CASES_TAC >> gvs [quoteD_def] >> dec;
val lambda27=lamb27 >| [
 irule (REWRITE_RULE [enc_def] liftO) >> simp [used_def,MEM_FILTER] >> rpt conj_tac >>
 TRY (metis_tac []) >> TRY (first_x_assum irule >> simp [] >> metis_tac []),
 irule (REWRITE_RULE [enc_def] (CONJUNCT2 (UNDISCH sharedBodyN) |> DISCH_ALL)) >>
 simp [] >> rpt conj_tac >> TRY (first_x_assum irule >> simp [] >> metis_tac [])];
val call27=invScope >> invCheck >> fs [orderedEdgeE_def] >> gvs [] >>
 fs [linkO_def] >> drule_all routingL >> strip_tac >> ih27;
val listUses27=prove(“∀args. (∀u. MEM u args ⇒ ∀path env.
 (MEM v (used (readO F (λx. 0) NodeO path env u)) ⇔ occursM v F u) ∧ (occursM v F u ⇒ MEM v xs)) ⇒
 ∀path env. (MEM v (used (readO F (λx. 0) ArgsO path env (enc args))) ⇔ occursM v T (enc args)) ∧
 (occursM v T (enc args) ⇒ MEM v xs)”,
 Induct >> simp [enc_def,Once readO_def,occursM_def,used_def] >> metis_tac []);
val uses27=prove(“∀xs e. scopedI ds xs e ⇒ ∀path env.
 (MEM v (used (readO F (λx. 0) NodeO path env e)) ⇔ occursM v F e) ∧ (occursM v F e ⇒ MEM v xs)”,
 ho_match_mp_tac (Q.SPEC ‘ds’ scopedI_ind) >> rpt conj_tac >> rpt gen_tac >>
 TRY strip_tac >> fs [] >> rpt gen_tac >> simp [enc_def] >> dec >>
 simp [used_def,MEM_FILTER,occursM_def] >> TRY (metis_tac [listUses27]));
val doneLam27=lambda27 >| [
 qexists_tac ‘v’ >> metis_tac [uses27,MEM],
 rw [used_def] >> Cases_on ‘FILTER (λy. y ≠ i) (used (readO F (λx. 0) NodeO (Cell (Num 0) path) (i::env) e))’ >> simp [] >>
 ‘MEM h (FILTER (λy. y ≠ i) (used (readO F (λx. 0) NodeO (Cell (Num 0) path) (i::env) e)))’ by metis_tac [MEM] >>
 fs [MEM_FILTER] >> metis_tac [uses27]];
