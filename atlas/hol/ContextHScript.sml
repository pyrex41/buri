open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open SynthGTheory;
open ShapeGapTheory Gap5Theory ShapeWireTheory;
open VectorHTheory ClosureGTheory GapGTheory ContractCaptureTheory Inter6Theory;
val _=new_theory "ContextH";
(* No evaluation of effectful operands. The claim constrains successful returns only. *)
Definition inferEnvH_def:
 (inferEnvH r (Lit v) = ExactV v) ∧
 (inferEnvH r (More a b) = PairV (inferEnvH r a) (inferEnvH r b)) ∧
 (inferEnvH r (Prim ConsK (More a (More b (Lit Nil)))) = PairV (inferEnvH r a) (inferEnvH r b)) ∧
 (inferEnvH r (Var i) = ExactV (case ALOOKUP r i of SOME v => v | NONE => Sym i)) ∧
 (inferEnvH r e = AnyV)
End
Theorem env_soundH:
 ∀r e n w v t. evalK q n r e w = (OK v,t) ⇒ satC (inferEnvH r e) v
Proof
 ho_match_mp_tac inferEnvH_ind >> rpt conj_tac >> rpt gen_tac >> simp [inferEnvH_def,satC_def] >>
 rpt strip_tac >> TRY (metis_tac [ok_litC] >> NO_TAC) >>
 TRY (drule ok_more >> metis_tac [] >> NO_TAC) >>
 TRY (Cases_on ‘n’ >> fs [evalK_def] >> Cases_on ‘ALOOKUP r i’ >> gvs [] >> NO_TAC) >>
 drule (SIMP_RULE std_ss [] (Q.INST [‘flag’|->‘T’] ok_build)) >> metis_tac []
QED
Definition retEnvH_def:
 retEnvH r ps rest x y ⇔ values6 ps x y ∧ satC (inferEnvH r rest) y
End
Theorem ansEnvH:
 ans6 R (values6 ps) x y ∧ (∀v w. y = (OK v,w) ⇒ satC (inferEnvH r rest) v) ⇒
 ans6 R (retEnvH r ps rest) x y
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> Cases_on ‘q’ >> Cases_on ‘q'’ >> simp [ans6_def,retEnvH_def]
QED
Theorem liftEnvH:
 vec C (values6 ps) n X (λk. evalK q k r rest t) ⇒
 vec C (retEnvH r ps rest) n X (λk. evalK q k r rest t)
Proof
 simp [vec_def,follows_def] >> rpt strip_tac >> res_tac >>
 metis_tac [ansEnvH,env_soundH,LESS_EQ_REFL]
QED
Theorem dispatchEnvH:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timed C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferEnvH r rest) (enc (prune ps vs)) ⇒ timed C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timed C p q (SUC n) l (Named i args) r (Named j rest)
Proof
 rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM vec_eq] >>
 ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘retEnvH r ps rest’ >> conj_tac
 >- (irule liftEnvH >> irule prune_run6 >> metis_tac [timed_def]) >>
 simp [retEnvH_def,values6_def,vec_eq] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []
QED
Theorem forwardedH:
 ALOOKUP r i = SOME (Cell s x) ∧
 LIST_REL fits6 [shapeD (packetKey s) (Sym 9);quoteD s] vs ∧
 satC (inferEnvH r (More (packet (Var i)) (Lit Nil)))
      (enc (prune [shapeD (packetKey s) (Sym 9);quoteD s] vs)) ⇒
 LIST_REL holds [shapeD (packetKey s) (Sym 9);quoteD s] vs
Proof
 Cases_on ‘vs’ >> simp [] >> Cases_on ‘t’ >> simp [] >>
 simp [fits6_def,prune_def,packet_def,eff6_def,inferEnvH_def,satC_def,enc_def] >>
 simp [staticD_def,shapeD_def,quoteD_def,enc_def] >> rpt strip_tac >> gvs [] >>
 metis_tac [SIMP_RULE (srw_ss()) [shapeD_def,quoteD_def,enc_def] holds_pair,SIMP_RULE (srw_ss()) [quoteD_def,enc_def] holds_literal,pairG,holds_any]
QED
Theorem lost_guardH:
 ¬entailsH [shapeD (packetKey s) (Sym 9);quoteD s] (More (packet (Var i)) (Lit Nil))
Proof
 simp [entailsH_def] >> qexists_tac ‘[Cell Nil Nil;s]’ >>
 simp [fits6_def,prune_def,packet_def,eff6_def,inferG_def,satC_def,enc_def] >>
 simp [staticD_def,shapeD_def,quoteD_def,enc_def] >>
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def,enc_def,pairG]
QED
val _=export_theory();
