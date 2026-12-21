open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractTheory ContractCaptureTheory ContractDriverTheory
 MixedFTheory RepairFTheory SiteITheory AgendaFTheory;
val _=new_theory "WitnessF";
Definition graphF_def:
 graphF s (l:envK) a (r:envK) b ⇔ ∃x. l = [(57,Cell s x);(58,s)] ∧ a = pickBody ∧ r = [(57,Cell s x)] ∧ b = Lit s
End
Theorem closed_mixedF:
 closedF srcF (slimS s) (graphF s)
Proof
 rw [closedF_def,graphF_def,pickBody_def] >>
 irule certF_computed >> qexists_tac ‘s’ >> reverse conj_tac
 >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell s x) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def,ALOOKUP_def]
QED
Theorem packetF:
 certF p q N [(113,s);(36,x)] (packet (Var 113)) [(36,x)] (packet (Lit s))
Proof
 simp [packet_def,eff6_def] >>
 REPEAT (FIRST [irule certF_prim,irule certF_pair,irule certF_value,conj_tac]) >>
 simp [leaf_def,ALOOKUP_def]
QED
Theorem planF:
 plan6 [(113,s);(36,x)] [packetKey s;quoteD s] (More (packet (Var 113)) (More (Var 113) (Lit Nil)))
 (More (packet (Lit s)) (Lit Nil)) [(packet (Var 113),packet (Lit s))]
Proof
 irule plan6_keep >> conj_tac >- simp [staticD_def,packetKey_def,shapeD_def,quoteD_def] >>
 irule plan6_omit >> simp [plan6_end6] >> irule pure5_leaf >> simp [leaf_def,ALOOKUP_def]
QED
Theorem repairedF:
 certF srcF (slimS s) (graphF s) [(113,s);(36,x)] callF [(36,x)] (afterS s)
Proof
 simp [callF_def,afterS_def] >> irule certF_mixed >>
 qexistsl_tac [‘pickBody’,‘Lit s’,‘[(113,ExactV s);(36,AnyV)]’,‘[(packet (Var 113),packet (Lit s))]’,
   ‘PairV (PairV (ExactV s) AnyV) (PairV (ExactV s) (ExactV Nil))’,
   ‘BuildC F (BuildC T (UseC 113 (ExactV s)) (EventC (UseC 36 AnyV))) (BuildC F (UseC 113 (ExactV s)) (GiveC Nil))’,
   ‘[packetKey s;quoteD s]’,‘[57;58]’] >>
 simp [srcF_def,slimS_def,ALOOKUP_def,planF,checkC_def,validC_def,resultC_def,codeC_def] >>
 simp [packet_def,eff6_def,contextC_def,ALOOKUP_def,satC_def,prune_def,staticD_def,packetKey_def,shapeD_def,quoteD_def] >>
 rpt strip_tac >> gvs [graphF_def,prune_def,staticD_def,quoteD_def,enc_def] >>
 TRY (simp [GSYM eff6_def,GSYM packet_def,packetF] >> NO_TAC) >>
 REPEAT CASE_TAC >> gvs [satC_def,enc_def]
QED
Theorem recoveredF:
 ∀s x ks out.
 replay srcF (λk. evalK srcF k [(113,s);(36,x)] callF initial) ks out ⇔
 replay (slimS s) (λk. evalK (slimS s) k [(36,x)] (afterS s) initial) ks out
Proof metis_tac [clientsF,closed_mixedF,repairedF,initial_related]
QED


Theorem embedB_F:
 ∀l a r b. certB p q N l a r b ⇒ certF p q N l a r b
Proof
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] certB_ind) >> rpt conj_tac >| [
 metis_tac [certF_contract],
 metis_tac [certF_computed],
 metis_tac [certF_pruned],
 metis_tac [certF_special],
 metis_tac [certF_chosen],
 metis_tac [certF_value],
 metis_tac [certF_pair],
 metis_tac [certF_prim],
 metis_tac [certF_seq],
 metis_tac [certF_branch],
 metis_tac [certF_localK],
 metis_tac [certF_lambda],
 metis_tac [certF_thunk],
 metis_tac [certF_invoke],
 metis_tac [certF_call],
 metis_tac [certF_fix],
 metis_tac [certF_yes],
 metis_tac [certF_no],
 metis_tac [certF_read],
 metis_tac [certF_slot],
 metis_tac [certF_trap],
 metis_tac [certF_enter],
 metis_tac [certF_view],
 metis_tac [certF_edge],
 metis_tac [certF_delay],
 metis_tac [certF_drop],
 metis_tac [certF_miss]]
QED
Theorem closed_embeddingF:
 closedB p q N ⇒ closedF p q N
Proof metis_tac [closedB_def,closedF_def,embedB_F]
QED
val _=export_theory();
