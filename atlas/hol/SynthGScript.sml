open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
val _=new_theory "SynthG";
(* No evaluation of effectful operands. The claim constrains successful returns only. *)
Definition inferG_def:
 (inferG (Lit v) = ExactV v) ∧
 (inferG (More a b) = PairV (inferG a) (inferG b)) ∧
 (inferG (Prim ConsK (More a (More b (Lit Nil)))) = PairV (inferG a) (inferG b)) ∧
 (inferG e = AnyV)
End
Theorem infer_soundG:
 ∀e n w v t. evalK q n r e w = (OK v,t) ⇒ satC (inferG e) v
Proof
 ho_match_mp_tac inferG_ind >> rpt conj_tac >> rpt gen_tac >> simp [inferG_def,satC_def] >>
 rpt strip_tac >> TRY (metis_tac [ok_litC] >> NO_TAC) >>
 TRY (drule ok_more >> metis_tac [] >> NO_TAC) >>
 drule (SIMP_RULE std_ss [] (Q.INST [‘flag’|->‘T’] ok_build)) >> metis_tac []
QED
Definition retainedG_def:
 retainedG ps rest x y ⇔ values6 ps x y ∧ satC (inferG rest) y
End
Theorem ansG:
 ans6 R (values6 ps) x y ∧ (∀v w. y = (OK v,w) ⇒ satC (inferG rest) v) ⇒
 ans6 R (retainedG ps rest) x y
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> Cases_on ‘q’ >> Cases_on ‘q'’ >> simp [ans6_def,retainedG_def]
QED
Theorem liftG:
 vec C (values6 ps) n X (λk. evalK q k r rest t) ⇒
 vec C (retainedG ps rest) n X (λk. evalK q k r rest t)
Proof
 simp [vec_def,follows_def] >> rpt strip_tac >> res_tac >>
 metis_tac [ansG,infer_soundG,LESS_EQ_REFL]
QED
Theorem dispatchG:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timed C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferG rest) (enc (prune ps vs)) ⇒ timed C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timed C p q (SUC n) l (Named i args) r (Named j rest)
Proof
 rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM vec_eq] >>
 ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘retainedG ps rest’ >> conj_tac
 >- (irule liftG >> irule prune_run6 >> metis_tac [timed_def]) >>
 simp [retainedG_def,values6_def,vec_eq] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []
QED
val _=export_theory();

