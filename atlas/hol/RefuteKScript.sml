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
open LocalJTheory AutoEscapeTheory FreshJTheory;
open ProjectKTheory ScopeKTheory RejectKTheory RejectHTheory WitnessJTheory;
val _=new_theory "RefuteK";
Definition callK_def:
 callK s = Named 186 (More (packet (projectK 113)) (More (foldedG s) (Lit Nil)))
End
Definition sendK_def:
 sendK j = Named j (More (packet (projectK 113)) (Lit Nil))
End
Definition matchesK_def:
 matchesK s k ⇔ k.rawH=outK s ∧ k.whyH=traceK ∧
 ALOOKUP k.srcH 186=SOME ([57;58],headH) ∧
 ALOOKUP k.srcH 190=SOME ([113;36],callK s) ∧
 ALOOKUP k.dstH (k.idsH 186 [shapeD (packetKey s) (Sym 9);quoteD s])=SOME ([57],Lit s) ∧
 ALOOKUP k.dstH (k.idsH 190 [shapeD (packetKey s) (Sym 9);Sym 9])=
 SOME ([113;36],sendK (k.idsH 186 [shapeD (packetKey s) (Sym 9);quoteD s]))
End
Theorem relay_memberK:
 matchesK s k ⇒
 netH k [(113,Cell (Cell s x) y);(36,z)] (callK s) [(113,Cell (Cell s x) y);(36,z)]
 (sendK (k.idsH 186 [shapeD (packetKey s) (Sym 9);quoteD s]))
Proof
 simp [matchesK_def] >> strip_tac >>
 simp [netH_def,graphG_def,outK_def,traceK_def,zipG_def,enc_def] >>
 qexistsl_tac [‘190’,‘[shapeD (packetKey s) (Sym 9);Sym 9]’,‘[113;36]’,‘[Cell (Cell s x) y;z]’] >>
 simp [rkK_def,enc_def,prune_def,nestedJ,holds_any] >> metis_tac []
QED
Theorem blockedK:
 matchesK s k ⇒ ¬closedEnv k.srcH k.dstH (netH k)
Proof
 strip_tac >> drule relay_memberK >> strip_tac >>
 fs [matchesK_def,closedEnv_def,callK_def,sendK_def] >>
 metis_tac [gapK,closedEnv_def]
QED
Theorem impossibleK:
 matchesK s k ⇒ specWF (inputK s) ∧ specOnline (inputK s) s k.rawH k.whyH ∧
 (∃checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedJ k (inputK s)) checks) ∧
 ∀checks. zipG k.rawH k.whyH=SOME (MAP FST checks) ∧ EVERY (issuedJ k (inputK s)) checks ⇒
 ¬EVERY (localJ k) checks
Proof
 strip_tac >> drule blockedK >> strip_tac >>
 ‘specOnline (inputK s) s k.rawH k.whyH’ by fs [matchesK_def,onlineK] >>
 mp_tac (Q.SPECL [‘k’,‘inputK s’,‘s’] driverJ) >> simp [wfK] >>
 strip_tac >> metis_tac [closeJ,NOT_EVERY]
QED
Definition firstK_def:
 firstK a = firstH (Prim ConsK (More a (More (Var 36) (Lit Nil))))
End
Definition leftK_def:
 leftK s : functions = [(2,[113;36],firstK (Var 113));(190,[113;36],callK s);(186,[57;58],headH)]
End
Definition rightK_def:
 rightK s : functions = [(186,[57],Lit s);(190,[113;36],sendK 186);(2,[36],firstK (Lit s))]
End
Definition namesK_def:
 namesK s (i:num) = if i=2 then rootKey s else if i=190 then rkK s else pkK s
End
Definition directK_def:
 directK s = <|srcH:=leftK s;dstH:=rightK s;idsH:=(λi ps. i);rawH:=outK s;whyH:=traceK|>
End
Theorem linkedK:
 tableH NONE (leftK s) (inputK s) ∧ tableH (SOME (namesK s)) (rightK s) (outK s) ∧ matchesK s (directK s)
Proof
 reverse (rpt conj_tac)
 >- simp [matchesK_def,directK_def,leftK_def,rightK_def,ALOOKUP_def] >>
 simp [leftK_def,rightK_def,inputK_def,outK_def,relayK_def,firstK_def,firstH_def,callK_def,foldedG_def,
       sendK_def,projectK_def,packet_def,eff6_def,headH_def,pickBody_def] >>
 NTAC 4 (simp [Once tableH_cases,enc_def,namesK_def]) >>
 REPEAT (CHANGED_TAC (simp [Once wireH_cases,enc_def,namesK_def,quoteD_def]))
QED
Theorem no_dischargeK:
 ∀s. specWF (inputK s) ∧ specOnline (inputK s) s (outK s) traceK ∧
 ¬closedEnv (leftK s) (rightK s) (netH (directK s)) ∧
 (∃checks. zipG (outK s) traceK=SOME (MAP FST checks) ∧ EVERY (issuedJ (directK s) (inputK s)) checks) ∧
 ∀checks. zipG (outK s) traceK=SOME (MAP FST checks) ∧ EVERY (issuedJ (directK s) (inputK s)) checks ⇒
 ¬EVERY (localJ (directK s)) checks
Proof
 gen_tac >> mp_tac (MATCH_MP impossibleK (CONJUNCT2 (CONJUNCT2 (SPEC_ALL linkedK)))) >>
 mp_tac (MATCH_MP blockedK (CONJUNCT2 (CONJUNCT2 (SPEC_ALL linkedK)))) >>
 simp [directK_def]
QED
val _=export_theory();
