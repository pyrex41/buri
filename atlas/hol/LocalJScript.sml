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
val _=new_theory "LocalJ";
Definition emitVarJ_def:
 emitVarJ i y b ⇔
 (∃v. y=quoteD v ∧ b=Lit v) ∨
 (y=Sym i ∧ b=Var i) ∨
 (∃pat. y=enc [Sym 38;pat;Sym i] ∧ b=Var i)
End
Definition variableOKJ_def:
 variableOKJ l r i y b ⇔ ∃v. ALOOKUP l i=SOME v ∧
 ((y=quoteD v ∧ b=Lit v) ∨
  (ALOOKUP r i=SOME v ∧ b=Var i ∧ (y=Sym i ∨ ∃pat. y=enc [Sym 38;pat;Sym i] ∧ holds pat v)))
End
Theorem bindingJ:
 ∀xs ps vs. LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ MEM i xs ⇒
 ∃y b. binding (Sym i) (formalsE xs) (enc ps) y ∧
 variableOKJ (ZIP (xs,vs)) (ZIP (prune ps xs,prune ps vs)) i y b
Proof
 Induct >> Cases_on ‘ps’ >> Cases_on ‘vs’ >> simp [] >>
 rpt gen_tac >> Cases_on ‘i=h''’ >> simp [formalsE_def,enc_def] >> strip_tac
 >- (qpat_x_assum ‘holds _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [holds_cases]) >> gvs []
     >- (qexistsl_tac [‘Sym h''’,‘Var h''’] >> simp [binding_dynamic,variableOKJ_def,prune_def,ALOOKUP_def])
     >- (qexistsl_tac [‘quoteD h'’,‘Lit h'’] >> simp [variableOKJ_def,ALOOKUP_def,quoteD_def,REWRITE_RULE [enc_def] binding_static])
     >> qexistsl_tac [‘enc [Sym 38;shapeD p q;Sym h'']’,‘Var h''’] >>
        simp [variableOKJ_def,prune_def,ALOOKUP_def,holds_pair] >> simp [shapeD_def,binding_shape])
 >> first_x_assum (qspecl_then [‘t’,‘t'’] mp_tac) >> simp [] >> strip_tac >> qexistsl_tac [‘y’,‘b’] >> conj_tac
 >- (irule binding_skip >> fs [formalsE_def]) >>
 Cases_on ‘staticD h’ >> fs [variableOKJ_def,ALOOKUP_def,prune_def]
QED
Theorem variable_resultJ:
 LENGTH xs=LENGTH ps ∧ LIST_REL holds ps vs ∧ MEM i xs ∧
 acalls [F;T;F;T;F;T] [Sym i;formalsE xs;enc ps] y ⇒
 ∃b. emitVarJ i y b ∧ shapeJ (ZIP (prune ps xs,prune ps vs)) y b ∧
 termJ src dst N (ZIP (xs,vs)) (ZIP (prune ps xs,prune ps vs)) y (Var i) b
Proof
 strip_tac >> drule_all bindingJ >> strip_tac >>
 drule RulesETheory.alookup_run >> strip_tac >> ‘y=y'’ by metis_tac [Work5Theory.w_unique_call] >>
 qexists_tac ‘b’ >> fs [variableOKJ_def] >> rpt strip_tac >> gvs [emitVarJ_def,termJ_def,literalJ,variableJ] >>
 rpt conj_tac >> TRY (irule viewJ >> metis_tac [] >> NO_TAC) >>
 TRY (irule certEnv_value >> simp [leaf_def] >> NO_TAC) >>
 fs [quoteD_def,enc_def] >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem edge_readyJ:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧ LENGTH vals=LENGTH ps ⇒
 historyJ (Sym i) (LENGTH vals) (enc hist) ∧
 ∃xs a b. ALOOKUP (srcJ f p) i=SOME (xs,a) ∧ LENGTH xs=LENGTH ps ∧
 ALOOKUP (dstJ g r) (labelsJ r (enc [Sym i;enc ps]))=SOME (prune ps xs,b)
Proof
 strip_tac >> drule_all universal_rowsG >> strip_tac >> gvs [] >>
 mp_tac (Q.INST [‘p’|->‘p’,‘s’|->‘s’,‘r’|->‘r’,‘d’|->‘d’,‘f’|->‘f’,‘g’|->‘g’] coverageJ) >>
 simp [] >> strip_tac >>
 ‘coveredJ (linkJ f g p r d) (enc [Sym i;enc ps])’ by metis_tac [EVERY_MEM] >>
 fs [coveredJ_def,linkJ_def] >>
 simp [historyJ_def] >> qexists_tac ‘signaturesE (defsE p)’ >>
 ‘ALL_DISTINCT (MAP FST (defsE p))’ by (fs [specWF_def] >> simp []) >>
 simp [arityE] >> fs [MEM_MAP,EVERY_MEM] >> PairCases_on ‘y’ >> gvs [] >>
 res_tac >> fs [signedG_def,formalsE_def] >> gvs [] >> metis_tac [signatureE]
QED
Theorem generated_callJ:
 specWF p ∧ specOnline p s r d ∧ zipG r d=SOME recs ∧
 MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧
 orderedEdgeE (Sym i) (enc vals) (edgeD (Sym i) ps vals why) ∧
 acalls [T;F;F;F;T;T] [Sym i;enc vals;enc hist] (edgeD (Sym i) ps vals why) ∧
 argsJ (srcJ f p) (dstJ g r) (netH (linkJ f g p r d)) l t (enc vals) args (spine5 bs) ∧
 LIST_REL (shapeJ t) vals bs ⇒
 certEnv (srcJ f p) (dstJ g r) (netH (linkJ f g p r d)) l (Named i args) t
 (Named (labelsJ r (enc [Sym i;enc ps])) (spine5 (prune ps bs)))
Proof
 strip_tac >> drule edge_columnsH >> strip_tac >>
 ‘LENGTH vals=LENGTH ps’ by metis_tac [LIST_REL_LENGTH] >>
 drule_all edge_readyJ >> disch_then (qspecl_then [‘g’,‘f’] strip_assume_tac) >>
 fs [netH_def,linkJ_def] >>
 irule (BETA_RULE (Q.INST [‘names’|->‘λi ps. labelsJ r (enc [Sym i;enc ps])’] dispatchJ)) >>
 simp [] >> metis_tac []
QED
val _=export_theory();
