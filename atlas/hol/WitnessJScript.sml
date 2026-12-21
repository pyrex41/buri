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
open ClosureGTheory ContextHTheory ContextualJTheory RejectHTheory;
val _=new_theory "WitnessJ";
Theorem keysJ:
 ∃rows. zipG (outH s) traceH=SOME rows ∧ MAP FST rows=[pkH s;rkH s;rootKey s]
Proof simp [outH_def,traceH_def,zipG_def,enc_def]
QED
Theorem nestedJ:
 holds (shapeD (packetKey s) (Sym 9)) v ⇔ ∃x y. v=Cell (Cell s x) y
Proof
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def] >>
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [packetKey_def,shapeD_def,quoteD_def] >>
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def] >> metis_tac []
QED
Theorem membersJ:
 generatedH s l a r b ⇔
 (∃x y. l=[(57,Cell (Cell s x) y);(58,s)] ∧ a=headH ∧ r=[(57,Cell (Cell s x) y)] ∧ b=Lit s) ∨
 (∃x y. l=[(113,Cell s x);(36,y)] ∧ a=callG s ∧ r=l ∧ b=sendH) ∨
 (∃x. l=[(113,s);(36,x)] ∧ a=firstH (Var 113) ∧ r=[(36,x)] ∧ b=firstH (Lit s))
Proof
 mp_tac (Q.INST [‘s’|->‘s’] keysJ) >> strip_tac >>
 simp [generatedH_def,graphG_def,pkH_def,rkH_def,rootKey_def,prove(“enc [Sym 8;z]=quoteD z”,simp [enc_def,quoteD_def])] >>
 simp [prove(“(u ∨ v) ∧ w ⇔ (u ∧ w) ∨ (v ∧ w)”,metis_tac []),EXISTS_OR_THM,
       nestedJ,pairG,exactG,holds_any,leftH_def,rightH_def,ALOOKUP_def] >>
 simp [PULL_EXISTS,prune_def,staticD_def,packetKey_def,quoteD_def,shapeD_def] >> metis_tac []
QED
Theorem relayJ:
 certEnv (leftH s) (rightH s) (generatedH s) [(113,Cell s x);(36,y)] (callG s)
  [(113,Cell s x);(36,y)] sendH
Proof
 simp [callG_def,sendH_def] >> irule certEnv_contextual >>
 qexistsl_tac [‘headH’,‘Lit s’,‘[(packet (Var 113),packet (Var 113))]’,
 ‘[shapeD (packetKey s) (Sym 9);quoteD s]’,‘[57;58]’] >>
 simp [leftH_def,rightH_def,ALOOKUP_def] >> rpt conj_tac
 >> TRY (irule plan6_keep >> simp [] >> irule plan6_omit >> simp [plan6_end6,folded_pureG] >> NO_TAC) >> TRY (simp [prune_def,staticD_def,packetKey_def,shapeD_def,quoteD_def] >> NO_TAC)
 >- (simp [packet_def,eff6_def] >>
     REPEAT (FIRST [irule certEnv_prim,irule certEnv_pair,irule certEnv_value,conj_tac]) >>
     simp [leaf_def,ALOOKUP_def])
 >> simp [membersJ,prune_def,packetKey_def,staticD_def,quoteD_def,shapeD_def,
                      inferEnvH_def,satC_def,fits6_def,ALOOKUP_def,packet_def,eff6_def] >>
 rpt strip_tac >> gvs [prune_def,staticD_def,quoteD_def,shapeD_def,enc_def,satC_def]
QED
Theorem entryJ:
 certEnv (leftH s) (rightH s) (generatedH s) [(113,s);(36,x)] (firstH (Var 113))
  [(36,x)] (firstH (Lit s))
Proof
 simp [firstH_def] >> irule certEnv_contextual >>
 qexistsl_tac [‘callG s’,‘sendH’,
 ‘[(Prim ConsK (More (Var 113) (More (Var 36) (Lit Nil))),Prim ConsK (More (Lit s) (More (Var 36) (Lit Nil))));(Var 36,Var 36)]’,
 ‘[packetKey s;Sym 9]’,‘[113;36]’] >>
 simp [leftH_def,rightH_def,ALOOKUP_def] >> rpt conj_tac
 >> TRY (irule plan6_keep >> simp [packetKey_def] >> irule plan6_keep >> simp [plan6_end6] >> NO_TAC) >> TRY (simp [prune_def,staticD_def,packetKey_def,shapeD_def,quoteD_def] >> NO_TAC)
 >- (rpt strip_tac >> gvs [] >>
     REPEAT (FIRST [irule certEnv_prim,irule certEnv_pair,irule certEnv_value,conj_tac]) >>
     simp [leaf_def,ALOOKUP_def])
 >> simp [membersJ,prune_def,packetKey_def,staticD_def,quoteD_def,shapeD_def,
                      inferEnvH_def,satC_def,fits6_def,ALOOKUP_def] >>
 rpt strip_tac >> gvs [prune_def,staticD_def,quoteD_def,shapeD_def,enc_def,satC_def]
QED
Theorem closedJ:
 closedEnv (leftH s) (rightH s) (generatedH s)
Proof
 simp [closedEnv_def,membersJ] >> rpt strip_tac >> gvs [entryJ,relayJ] >>
 simp [headH_def,pickBody_def] >>
 irule certEnv_computed >> qexists_tac ‘s’ >> reverse conj_tac >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell s x) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> reverse conj_tac >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell (Cell s x) y) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def,ALOOKUP_def]
QED
Theorem recoveredJ:
 ∀s. specWF (inputH s) ∧ specOnline (inputH s) s (outH s) traceH ∧
 ¬closedPlus (leftH s) (rightH s) (generatedH s) ∧ closedEnv (leftH s) (rightH s) (generatedH s)
Proof metis_tac [blockedH,closedJ]
QED
Theorem replayJ:
 worlds (certEnv (leftH s) (rightH s) (generatedH s)) w t ⇒
 ∀ks out. replay (leftH s) (λk. evalK (leftH s) k [(113,s);(36,x)] (firstH (Var 113)) w) ks out ⇔
 replay (rightH s) (λk. evalK (rightH s) k [(36,x)] (firstH (Lit s)) t) ks out
Proof metis_tac [clientsEnv,closedJ,entryJ]
QED
val _=export_theory();
