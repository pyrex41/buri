val nil27=dec >> simp [lowerK_nil] >> Cases_on ‘vals’ >> Cases_on ‘qs’ >> simp [enc_def] >>
 qexists_tac ‘[]’ >> simp [prune_def,enc_def,spine5_def,lowerK_nil,Once readO_def];
val more27=invCheck >> Cases_on ‘args’ >> gvs [enc_def] >> drule splitL >> strip_tac >> ih27 >>
 conj_tac >- (dec >> irule lowerK_cons >> simp []) >>
 Cases_on ‘vals’ >> Cases_on ‘qs’ >> simp [enc_def] >> rpt strip_tac >> gvs [] >>
 qpat_x_assum ‘∀env dest outer. _ ⇒ _ ∧ _’ (qspecl_then [‘env’,‘if staticD h' then dest else Cell (Num 1) dest’,‘outer’] mp_tac) >>
 simp [] >> strip_tac >> first_x_assum (qspec_then ‘t''’ mp_tac) >> simp [] >> strip_tac >>
 qexists_tac ‘readO T (labelsJ r) NodeO (Cell (Num 0) dest) outer h::bs’ >>
 Cases_on ‘staticD h'’ >> gvs [literalOnlyE_def,prune_def,spine5_def,enc_def] >>
 TRY (qpat_x_assum ‘staticD _’ (strip_assume_tac o REWRITE_RULE [staticD_def,quoteD_def]) >> gvs []) >>
 dec >> simp [used_def] >> rpt (CHANGED_TAC (fs [Once readO_def])) >> metis_tac [lowerK_cons];
val enter27=call27 >> qpat_x_assum ‘∀env dest outer. _ ⇒ _ ∧ _’ (qspecl_then [‘env’,‘dest’,‘outer’] mp_tac) >>
 simp [EVERY_MEM] >> strip_tac >> first_x_assum (qspec_then ‘ps'’ mp_tac) >> simp [] >> strip_tac >>
 ‘LENGTH xs''=LENGTH ps'’ by metis_tac [LIST_REL_LENGTH] >>
 drule_all lowerK_enter >> disch_then (qspec_then ‘why’ mp_tac) >>
 simp [linkJ_def,edgeD_def,enc_def] >> dec;
val strong27=ho_match_mp_tac (Q.SPEC ‘linkO p r d’ proofK_strongind) >> rpt conj_tac >> rpt gen_tac >> TRY (disch_then strip_assume_tac) >> rpt gen_tac >> TRY (disch_then strip_assume_tac) >> gvs [];
val audit27=start27 >> sg gen27 >| [strong27,finish27] >| [hd first27,List.nth(first27,1),doneLam27,effect27,yes27 >> select27,no27 >> select27,open27,enter27,ALL_TAC,nil27,more27];
val split27=invScope >> invCheck;
val un27=prove(“proofK k T (Cell a Nil) ns ps h path y c P ⇒ ∃x. y=Cell x Nil”,
 disch_then (strip_assume_tac o ONCE_REWRITE_RULE [proofK_cases]) >> gvs [] >>
 qpat_x_assum ‘proofK _ T _ _ _ _ _ _ _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [proofK_cases]) >> gvs []);
val bin27=prove(“proofK k T (Cell a (Cell b Nil)) ns ps h path y c P ⇒ ∃x z. y=Cell x (Cell z Nil)”,
 disch_then (strip_assume_tac o ONCE_REWRITE_RULE [proofK_cases]) >> gvs [] >> metis_tac [un27]);
val keepReach27=prove(“reachL k F (Cell tag ys) ∧ tag ≠ Sym 8 ∧ tag ≠ Sym 38 ∧ tag ≠ Sym 39 ⇒ reachL k T ys”,
 simp [reachL_def] >> rpt strip_tac >> qpat_x_assum ‘scan F _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [scan_cases]) >> gvs [] >> metis_tac []);
val shape27=split27 >> (drule un27 ORELSE drule bin27) >> strip_tac >> gvs [] >>
 qpat_x_assum ‘∀xs vs env dest outer. _’ (qspecl_then [‘xs’,‘vs’,‘env’,‘dest’,‘outer’] mp_tac) >>
 simp [Once (GSYM (CONJUNCT2 enc_def))] >> strip_tac;
