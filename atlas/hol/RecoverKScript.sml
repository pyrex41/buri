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
open BoundsKTheory ContextualKTheory ProjectKTheory ScopeKTheory RefuteKTheory RejectKTheory WitnessJTheory;
val _=new_theory "RecoverK";
Definition generatedK_def:
 generatedK s = graphG (leftK s) (rightK s) (λi ps. i) (outK s) traceK
End
Theorem keysK:
 ∃rows. zipG (outK s) traceK=SOME rows ∧ MAP FST rows=[pkK s;rkK s;rootKey s]
Proof simp [outK_def,traceK_def,zipG_def,enc_def]
QED
Theorem membersK:
 generatedK s l a r b ⇔
 (∃x y. l=[(57,Cell (Cell s x) y);(58,s)] ∧ a=headH ∧ r=[(57,Cell (Cell s x) y)] ∧ b=Lit s) ∨
 (∃x y z. l=[(113,Cell (Cell s x) z);(36,y)] ∧ a=callK s ∧ r=l ∧ b=(sendK 186)) ∨
 (∃x. l=[(113,s);(36,x)] ∧ a=firstK (Var 113) ∧ r=[(36,x)] ∧ b=firstK (Lit s))
Proof
 mp_tac (Q.INST [‘s’|->‘s’] keysK) >> strip_tac >>
 simp [generatedK_def,graphG_def,pkK_def,rkK_def,rootKey_def,prove(“enc [Sym 8;z]=quoteD z”,simp [enc_def,quoteD_def])] >>
 simp [prove(“(u ∨ v) ∧ w ⇔ (u ∧ w) ∨ (v ∧ w)”,metis_tac []),EXISTS_OR_THM,
       nestedJ,pairG,exactG,holds_any,leftK_def,rightK_def,ALOOKUP_def] >>
 simp [PULL_EXISTS,prune_def,staticD_def,packetKey_def,quoteD_def,shapeD_def] >> metis_tac []
QED
Theorem checkRelayK:
 certBound (leftK s) (rightK s) (generatedK s) [(113,Cell (Cell s x) z);(36,y)] (callK s)
  [(113,Cell (Cell s x) z);(36,y)] (sendK 186)
Proof
 simp [callK_def,sendK_def] >> irule certBound_projection >>
 qexistsl_tac [‘headH’,‘Lit s’,‘[(packet (projectK 113),packet (projectK 113))]’,
 ‘[shapeD (packetKey s) (Sym 9);quoteD s]’,‘[57;58]’] >>
 simp [leftK_def,rightK_def,ALOOKUP_def] >> rpt conj_tac
 >> TRY (irule plan6_keep >> simp [] >> irule plan6_omit >> simp [plan6_end6,folded_pureG] >> NO_TAC) >> TRY (simp [prune_def,staticD_def,packetKey_def,shapeD_def,quoteD_def] >> NO_TAC)
 >- (simp [packet_def,projectK_def,eff6_def] >>
     REPEAT (FIRST [irule certBound_prim,irule certBound_pair,irule certBound_value,conj_tac]) >>
     simp [leaf_def,ALOOKUP_def])
 >> simp [membersK,prune_def,packetKey_def,staticD_def,quoteD_def,shapeD_def,
                      inferBoundK_def,componentK_def,satC_def,fits6_def,ALOOKUP_def,packet_def,projectK_def,eff6_def] >>
 rpt strip_tac >> gvs [prune_def,staticD_def,quoteD_def,shapeD_def,enc_def,satC_def]
QED
Theorem entryK:
 certBound (leftK s) (rightK s) (generatedK s) [(113,s);(36,x)] (firstK (Var 113))
  [(36,x)] (firstK (Lit s))
Proof
 simp [firstK_def,firstH_def] >> irule certBound_projection >>
 qexistsl_tac [‘callK s’,‘(sendK 186)’,
 ‘[(Prim ConsK (More (Prim ConsK (More (Var 113) (More (Var 36) (Lit Nil)))) (More (Var 36) (Lit Nil))),Prim ConsK (More (Prim ConsK (More (Lit s) (More (Var 36) (Lit Nil)))) (More (Var 36) (Lit Nil))));(Var 36,Var 36)]’,
 ‘[shapeD (packetKey s) (Sym 9);Sym 9]’,‘[113;36]’] >>
 simp [leftK_def,rightK_def,ALOOKUP_def] >> rpt conj_tac
 >> TRY (irule plan6_keep >> simp [packetKey_def] >> irule plan6_keep >> simp [plan6_end6] >> NO_TAC) >> TRY (simp [prune_def,staticD_def,packetKey_def,shapeD_def,quoteD_def] >> NO_TAC)
 >- (rpt strip_tac >> gvs [] >>
     REPEAT (FIRST [irule certBound_prim,irule certBound_pair,irule certBound_value,conj_tac]) >>
     simp [leaf_def,ALOOKUP_def])
 >> simp [membersK,prune_def,packetKey_def,staticD_def,quoteD_def,shapeD_def,
                      inferBoundK_def,componentK_def,satC_def,fits6_def,ALOOKUP_def] >>
 rpt strip_tac >> gvs [prune_def,staticD_def,quoteD_def,shapeD_def,enc_def,satC_def]
QED
Theorem closedK:
 closedBound (leftK s) (rightK s) (generatedK s)
Proof
 simp [closedBound_def,membersK] >> rpt strip_tac >> gvs [entryK,checkRelayK] >>
 simp [headH_def,pickBody_def] >>
 irule certBound_computed >> qexists_tac ‘s’ >> reverse conj_tac >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell s x) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> reverse conj_tac >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell (Cell s x) y) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def,ALOOKUP_def]
QED
Theorem recoveredK:
 ∀s. specWF (inputK s) ∧ specOnline (inputK s) s (outK s) traceK ∧
 ¬closedEnv (leftK s) (rightK s) (generatedK s) ∧ closedBound (leftK s) (rightK s) (generatedK s)
Proof gen_tac >> mp_tac (Q.SPEC ‘s’ no_dischargeK) >> simp [netH_def,directK_def,generatedK_def,REWRITE_RULE [generatedK_def] closedK]
QED
Theorem replayK:
 worlds (certBound (leftK s) (rightK s) (generatedK s)) w t ⇒
 ∀ks out. replay (leftK s) (λk. evalK (leftK s) k [(113,s);(36,x)] (firstK (Var 113)) w) ks out ⇔
 replay (rightK s) (λk. evalK (rightK s) k [(36,x)] (firstK (Lit s)) t) ks out
Proof metis_tac [clientsBound,closedK,entryK]
QED
val _=export_theory();
