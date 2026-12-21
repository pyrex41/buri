open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory;
val _=new_theory "EntryG";

(* Necessary condition for an issuer under the direct tableS interpretation.
   Quantify even over noncomputable graph choices. *)
Definition directG_def:
 directG p s r ⇔
 ∀src dst names u v a b x.
 tableS NONE src p ∧ tableS (SOME names) dst r ∧
 (∀i j. names i = names j ⇔ i = j) ∧ names 2 = rootKey s ∧
 ALOOKUP src 2 = SOME ([u;v],a) ∧ ALOOKUP dst 2 = SOME ([v],b) ⇒
 ∃N. closedF src dst N ∧ certF src dst N [(u,s);(v,x)] a [(v,x)] b
End
Theorem fails_directG:
 ¬directG (sourceG s) s (residualF s)
Proof
 simp [directG_def] >> qexistsl_tac [‘srcG s’,‘slimS s’,‘namesF s’,‘113’,‘36’,‘callG s’,‘afterS s’,‘Nil’] >>
 mp_tac (Q.INST [‘x’|->‘Nil’,‘s’|->‘s’] folded_refutationG) >> strip_tac >>
 simp [] >> simp [namesF_def,rootKey_def,quoteD_def,enc_def,srcG_def,slimS_def,ALOOKUP_def] >> fs [srcG_def,slimS_def] >> metis_tac []
QED
Theorem direct_issuance_refutedG:
 ¬(∀p s r d. specWF p ∧ specOnline p s r d ⇒ directG p s r)
Proof metis_tac [folded_wfG,folded_onlineG,fails_directG]
QED
Theorem entry_replayG:
 closedF p q N ∧ ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y. MEM (x,y) obs ⇒ certF p q N l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferG rest) (enc (prune ps vs)) ⇒
   N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 ∀ks out. replay p (λk. evalK p k l (Named i args) initial) ks out ⇔
           replay q (λk. evalK q k r (Named j rest) initial) ks out
Proof
 strip_tac >>
 ‘∀n. timed (certF p q N) p q n l (Named i args) r (Named j rest)’ by
 (Cases >- simp [idle] >> irule dispatchG >>
  qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >> simp [] >> metis_tac [closedF_def,guardedF]) >>
 simp [replay_def] >> rpt gen_tac >> ho_match_mp_tac (GEN_ALL replay_step) >>
 qexists_tac ‘certF p q N’ >> metis_tac [guardedF,timed_def,initial_related,dialogue_sound]
QED
Theorem closed_pickG:
 closedF p (slimS s) (graphF s)
Proof
 rw [closedF_def,graphF_def,pickBody_def] >>
 irule certF_computed >> qexists_tac ‘s’ >> reverse conj_tac
 >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell s x) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def,ALOOKUP_def]
QED
Theorem folded_pureG:
 pure5 l (foldedG s) s
Proof
 simp [foldedG_def] >> irule pure5_prim >> qexists_tac ‘Cell (Cell s Nil) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem recoveredG:
 ∀s x ks out.
 replay (srcG s) (λk. evalK (srcG s) k [(113,s);(36,x)] (callG s) initial) ks out ⇔
 replay (slimS s) (λk. evalK (slimS s) k [(36,x)] (afterS s) initial) ks out
Proof
 simp [callG_def,afterS_def] >> rpt gen_tac >> irule entry_replayG >>
 qexistsl_tac [‘graphF s’,‘pickBody’,‘Lit s’,‘[(packet (Var 113),packet (Lit s))]’,
    ‘[packetKey s;quoteD s]’,‘[57;58]’] >>
 simp [closed_pickG,srcG_def,slimS_def,ALOOKUP_def,packetF] >>
 ‘plan6 [(113,s);(36,x)] [packetKey s;quoteD s] (More (packet (Var 113)) (More (foldedG s) (Lit Nil)))
 (More (packet (Lit s)) (Lit Nil)) [(packet (Var 113),packet (Lit s))]’ by
 (irule plan6_keep >> conj_tac >- simp [staticD_def,packetKey_def,shapeD_def,quoteD_def] >>
  irule plan6_omit >> simp [plan6_end6,folded_pureG]) >>
 simp [] >> simp [packet_def,eff6_def,prune_def,packetKey_def,staticD_def,quoteD_def,shapeD_def,
                      inferG_def,graphF_def,satC_def,fits6_def] >>
 rpt strip_tac >> gvs [prune_def,staticD_def,quoteD_def,shapeD_def,enc_def,satC_def]
QED
val _=export_theory();

