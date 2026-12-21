open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open OnlineContractTheory;
val _=new_theory "IssuedContract";
Definition stackFor_def:
 (stackFor n base [] = ReturnC) ∧
 (stackFor n base (x::xs) = CaptureC n x (base+n) (stackFor (SUC n) base xs))
End
Definition stackOf_def:
 stackOf xs = stackFor 0 (SUC (57+SUM xs)) xs
End
Definition pairClaim_def:
 pairClaim s = PairV (ExactV s) AnyV
End
Definition argProof_def:
 argProof s = BuildC F (BuildC T (UseC 113 (ExactV s)) (EventC (UseC 36 AnyV))) (GiveC Nil)
End
Definition leafProof_def:
 leafProof s = ProjectC T (ExactV s) AnyV (UseC 57 (pairClaim s))
End
Definition fullC_def:
 fullC xs : functions = [(2,[113;36],beforeS);(186,[57],srcC (stackOf xs) pickBody)]
End
Definition slimC_def:
 slimC xs s : functions = [(186,[57],dstC (stackOf xs) (Lit s));(2,[36],afterS s)]
End
Theorem legal_chain:
 ∀xs n base. SUM xs < base ∧ ¬MEM 57 xs ⇒ legalC [(57,p)] (stackFor n base xs)
Proof
 Induct >> simp [SUM,stackFor_def,legalC_def,ALOOKUP_def] >> rpt strip_tac >>
 TRY decide_tac >> first_x_assum irule >> simp [] >> decide_tac
QED
Theorem seal_chain:
 ¬MEM 57 xs ⇒ sealC [(57,pairClaim s)] (stackOf xs) pickBody s (leafProof s)
Proof
 simp [stackOf_def,sealC_def,coveredC_def,used_def,validC_def,resultC_def,codeC_def,
 ALOOKUP_def,quietC_def,leafProof_def,checkC_def,pickBody_def,pairClaim_def] >>
 rw [] >> gvs [] >> irule legal_chain >> simp []
QED
Theorem packet_cert:
 cert6 p q N [(113,s);(36,x)] (More (packet (Var 113)) (Lit Nil)) [(36,x)] (More (packet (Lit s)) (Lit Nil))
Proof
 simp [packet_def,eff6_def] >>
 REPEAT (FIRST [irule cert6_prim,irule cert6_pair,irule cert6_value,conj_tac]) >>
 simp [leaf_def,ALOOKUP_def]
QED
Theorem pass_chain:
 ¬MEM 57 xs ⇒ passC (fullC xs) (slimC xs s) N [(113,s);(36,x)] 186
 (More (packet (Var 113)) (Lit Nil)) [(36,x)] 186 (More (packet (Lit s)) (Lit Nil))
 [(113,ExactV s);(36,AnyV)] (PairV (pairClaim s) (ExactV Nil)) (argProof s)
Proof
 simp [passC_def,fullC_def,slimC_def,ALOOKUP_def,packet_cert] >>
 simp [argProof_def,checkC_def,validC_def,resultC_def,codeC_def,ALOOKUP_def,
 packet_def,eff6_def,pairClaim_def,satC_def] >> rpt strip_tac >>
 TRY (rw [contextC_def,ALOOKUP_def] >> BasicProvers.every_case_tac >> gvs [satC_def] >> NO_TAC) >>
 gvs [argsK_def] >> irule captureC >>
 qexistsl_tac [‘[(57,pairClaim s)]’,‘leafProof s’] >>
 simp [seal_chain] >> rw [contextC_def,ALOOKUP_def] >> BasicProvers.every_case_tac >> gvs [satC_def,pairClaim_def]
QED
Theorem issuanceC:
 ¬MEM 57 xs ⇒
 (∀out. acalls [F;F;F;F;F] [programC (rawC xs);s] out ⇔
 out = outputC s (residualC 0 xs s) (trailC 0 xs)) ∧
 (∀x ks out. replay (fullC xs) (λk. evalK (fullC xs) k [(113,s);(36,x)] beforeS initial) ks out ⇔
 replay (slimC xs s) (λk. evalK (slimC xs s) k [(36,x)] (afterS s) initial) ks out)
Proof
 strip_tac >> simp [onlineC,beforeS_def,afterS_def] >> gen_tac >>
 match_mp_tac (GEN_ALL call_clients) >>
 qexistsl_tac [‘argProof s’,‘PairV (pairClaim s) (ExactV Nil)’,‘[(113,ExactV s);(36,AnyV)]’,‘λl a r b. F’] >>
 simp [closed6_def,pass_chain]
QED
val _=export_theory();

