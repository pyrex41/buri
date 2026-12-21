val bindingView27=prove(
 “∀ns ps y. binding (Sym i) ns ps y ⇒ ∀pat. y=enc [Sym 38;pat;Sym i] ⇒ ∃d. pat=Cell (Sym 86) d”,
 ho_match_mp_tac (Q.SPEC ‘Sym i’ binding_ind) >> simp [enc_def] >> metis_tac []);
val lookupFact27=prove(
 “binding (Sym i) ns pats y ∧ variableOKJ l r i y b ⇒ fact27 r (probeE l (Var i)) y”,
 simp [variableOKJ_def,probeE_def] >> rpt strip_tac >>
 TRY (gvs [quoteD_def,fact27] >> NO_TAC) >>
 ‘∃d. pat=Cell (Sym 86) d’ by metis_tac [bindingView27] >>
 qpat_x_assum ‘holds _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [holds_cases]) >>
 gvs [fact27,quoteD_def,shapeD_def,enc_def] >> metis_tac [chainRules27]);
val variableFact27=prove(
 “LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ MEM i xs ∧
 acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ⇒
 fact27 (ZIP (prune ps xs,prune ps vs)) (probeE (ZIP (xs,vs)) (Var i)) y”,
 strip_tac >> drule_all bindingJ >> strip_tac >>
 drule RulesETheory.alookup_run >> strip_tac >> ‘y=y'’ by metis_tac [Work5Theory.w_unique_call] >>
 metis_tac [lookupFact27]);
val factsGoal27=“∀m e ns pats h path y c P. proofK k m e ns pats h path y c P ⇒
 ∀names keys vals env. ns=formalsE names ∧ pats=enc keys ∧ LENGTH names=LENGTH keys ∧ LIST_REL holds keys vals ∧
 (if m then ∃args. e=enc args ∧ EVERY (scopedI ds names) args else scopedI ds names e) ⇒
 if m then arguments27 (ZIP(names,vals)) (ZIP(prune keys names,prune keys vals))
     (readO F (λx. 0) ArgsO path env e) y
 else fact27 (ZIP(prune keys names,prune keys vals))
     (probeE (ZIP(names,vals)) (readO F (λx. 0) NodeO path env e)) y”;
val startFacts27=ho_match_mp_tac (Q.SPEC ‘k’ proofK_ind) >> rpt conj_tac >>
 rpt gen_tac >> TRY (disch_then strip_assume_tac) >> rpt gen_tac >> TRY (disch_then strip_assume_tac) >> gvs [];
val takeIH27=qpat_x_assum ‘∀names vals env. _’ (qspecl_then [‘names’,‘vals’,‘env’] mp_tac) >> simp [] >> strip_tac;
val selectedFact27=fs [enc_def] >> invScope >> takeIH27 >> takeIH27 >>
 fs [fact27] >> dec >> simp [probeE_def];
val primFact27=invScope >>
 qpat_x_assum ‘∀names vals env. _’ (qspecl_then [‘names’,‘vals’,‘env’] mp_tac) >>
 simp [] >> (impl_tac >- ((qexists_tac ‘[a]’ >> simp [enc_def] >> NO_TAC) ORELSE
 (qexists_tac ‘[a;b]’ >> simp [enc_def]))) >>
 rpt (CHANGED_TAC (simp [Once readO_def,arguments27])) >> rpt strip_tac >> gvs [] >>
 drule run27 >> strip_tac >>
 ((irule unaryFact27 ORELSE irule binaryFact27) >> simp [] >> metis_tac []);
val factCases27=[
 (simp [enc_def,fact27] >> dec >> simp [probeE_def]),
 (invScope >> dec >> irule variableFact27 >> simp []),
 simp [enc_def,fact27],simp [enc_def,fact27],
 selectedFact27,selectedFact27,simp [enc_def,fact27],
 (fs [orderedEdgeE_def,edgeD_def,enc_def] >> gvs [fact27]),
 primFact27,
 (dec >> simp [arguments27]),(Cases_on ‘args’ >> gvs [enc_def] >> simp [Once readO_def,arguments27] >> metis_tac [])];
val generatedFacts27=prove(factsGoal27,startFacts27 >| factCases27);
val nodeFacts27=prove(
 “proofK k F e (formalsE xs) (enc ps) h path y c P ∧ scopedI ds xs e ∧
   LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ⇒
   fact27 (ZIP(prune ps xs,prune ps vs)) (probeE (ZIP(xs,vs)) (readO F (λx. 0) NodeO path env e)) y”,
 strip_tac >> drule (Q.INST [‘ds’|->‘ds’] generatedFacts27) >>
 disch_then (qspecl_then [‘ds’,‘xs’,‘ps’,‘vs’,‘env’] mp_tac) >> simp []);
val singletonFacts27=prove(
 “proofK k T (Cell a Nil) (formalsE xs) (enc ps) h path (Cell x Nil) c P ∧
   scopedI ds xs a ∧ LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ⇒
   fact27 (ZIP(prune ps xs,prune ps vs))
    (probeE (ZIP(xs,vs)) (readO F (λx. 0) NodeO (Cell (Num 0) path) env a)) x”,
 strip_tac >> drule (Q.INST [‘ds’|->‘ds’] generatedFacts27) >>
 disch_then (qspecl_then [‘ds’,‘xs’,‘ps’,‘vs’,‘env’] mp_tac) >>
 simp [] >> (impl_tac >- (qexists_tac ‘[a]’ >> simp [enc_def])) >>
 rpt (CHANGED_TAC (simp [Once readO_def,arguments27])));
