open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open pred_setTheory Work5Theory Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
val _=new_theory "ClosureG";
Definition generatedG_def:
 generatedG s = graphG (srcG s) (slimS s) (λi ps. i) (residualF s) traceG
End
Theorem keysG:
 ∃rows. zipG (residualF s) traceG = SOME rows ∧ MAP FST rows = [namesF s 186;namesF s 2]
Proof simp [residualF_def,traceG_def,enc_def,zipG_def]
QED
Theorem pairG:
 holds (packetKey s) v ⇔ ∃x. v = Cell s x
Proof
 simp [packetKey_def] >> PURE_ONCE_REWRITE_TAC [holds_cases] >>
 simp [shapeD_def,quoteD_def] >>
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def]
QED
Theorem exactG:
 holds (quoteD s) v ⇔ v=s
Proof PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def] >> metis_tac []
QED
Theorem membersG:
 generatedG s l a r b ⇔ graphF s l a r b ∨
 (∃x. l = [(113,s);(36,x)] ∧ a = callG s ∧ r = [(36,x)] ∧ b = afterS s)
Proof
 mp_tac (Q.INST [‘s’|->‘s’] keysG) >> strip_tac >>
 simp [generatedG_def,graphG_def,namesF_def] >>
 simp [prove(“(u ∨ v) ∧ w ⇔ (u ∧ w) ∨ (v ∧ w)”,metis_tac []),EXISTS_OR_THM,pairG,exactG,holds_any,srcG_def,slimS_def,ALOOKUP_def,graphF_def] >>
 simp [PULL_EXISTS,prune_def,staticD_def,packetKey_def,quoteD_def,shapeD_def] >> metis_tac []
QED
Theorem entryG:
 certPlus (srcG s) (slimS s) (generatedG s) [(113,s);(36,x)] (callG s) [(36,x)] (afterS s)
Proof
 simp [callG_def,afterS_def] >> irule certPlus_retained >>
 qexistsl_tac [‘pickBody’,‘Lit s’,‘[(packet (Var 113),packet (Lit s))]’,
    ‘[packetKey s;quoteD s]’,‘[57;58]’] >>
 ‘plan6 [(113,s);(36,x)] [packetKey s;quoteD s] (More (packet (Var 113)) (More (foldedG s) (Lit Nil)))
 (More (packet (Lit s)) (Lit Nil)) [(packet (Var 113),packet (Lit s))]’ by
 (irule plan6_keep >> conj_tac >- simp [staticD_def,packetKey_def,shapeD_def,quoteD_def] >>
  irule plan6_omit >> simp [plan6_end6,folded_pureG]) >>
 simp [srcG_def,slimS_def,ALOOKUP_def, MATCH_MP (SPEC_ALL embedF_Plus) packetF] >>
 simp [packet_def,eff6_def,prune_def,packetKey_def,staticD_def,quoteD_def,shapeD_def,
                      inferG_def,membersG,graphF_def,satC_def,fits6_def] >>
 rpt strip_tac >> gvs [prune_def,staticD_def,quoteD_def,shapeD_def,enc_def,satC_def]
QED
Theorem closed_generatedG:
 closedPlus (srcG s) (slimS s) (generatedG s)
Proof
 simp [closedPlus_def,membersG] >> rpt strip_tac >> gvs [entryG] >>
 fs [graphF_def,pickBody_def] >>
 irule certPlus_computed >> qexists_tac ‘s’ >> reverse conj_tac
 >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell s x) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def,ALOOKUP_def]
QED



Theorem unconditional_rowsG:
 ∀p s. specWF p ⇒ ∃r d rows.
 (∀a b. specOnline p s a b ⇔ a = r ∧ b = d) ∧
 zipG r d = SOME rows ∧ EVERY (signedG p) rows ∧ ALL_DISTINCT (MAP FST rows) ∧
 MEM (rootKey s) (MAP FST rows) ∧ specSitesResolved p r d ∧
 ∀k v y c. MEM (k,v,y,c) rows ⇒ ∃xs. scan F y xs ∧ set xs ⊆ set (MAP FST rows)
Proof
 rpt strip_tac >> mp_tac (Q.INST [‘s’|->‘s’] bundleF) >> simp [] >> strip_tac >>
 ‘specOnline p s (recordsD (formF p) (bodyF p) out) (Work5$certs5 (proofF p) out)’ by simp [] >>
 drule_all universal_rowsG >> strip_tac >> drule_all structural_graphF >> strip_tac >>
 qexistsl_tac [‘recordsD (formF p) (bodyF p) out’,‘Work5$certs5 (proofF p) out’,‘rs'’] >> simp [] >> metis_tac []
QED
Theorem same_graphG:
 ∀s. specWF (sourceG s) ∧ specOnline (sourceG s) s (residualF s) traceG ∧
 ¬closedF (srcG s) (slimS s) (generatedG s) ∧
 closedPlus (srcG s) (slimS s) (generatedG s)
Proof
 simp [folded_wfG,folded_onlineG,closed_generatedG] >>
 simp [generatedG_def] >> gen_tac >> irule generated_gapG >> simp []
QED
val _=export_theory();
