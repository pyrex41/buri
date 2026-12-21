open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open SynthGTheory;
open ShapeGapTheory Gap5Theory ShapeWireTheory;
open VectorHTheory ClosureGTheory GapGTheory ContractCaptureTheory Inter6Theory;
val _=new_theory "BoundsK";
(* No evaluation of effectful operands. The claim constrains successful returns only. *)
Definition componentK_def:
 (componentK left (PairV a b) = if left then a else b) ∧
 (componentK left (ExactV (Cell x y)) = ExactV (if left then x else y)) ∧
 (componentK left c = AnyV)
End
Theorem component_soundK:
 satC c (Cell x y) ⇒ satC (componentK left c) (if left then x else y)
Proof Cases_on ‘c’ >> Cases_on ‘left’ >> simp [satC_def,componentK_def] >> rpt strip_tac >> gvs [componentK_def,satC_def]
QED
Theorem project_boundK:
 (∀m w x u. evalK q m r a w=(OK x,u) ⇒ satC c x) ∧
 evalK q n r (Prim (if left then HdK else TlK) (More a (Lit Nil))) w = (OK v,t) ⇒
 satC (componentK left c) v
Proof
 strip_tac >> drule ok_prim >> strip_tac >> drule ok_more >> strip_tac >>
 imp_res_tac ok_litC >> res_tac >> Cases_on ‘x'’ >> Cases_on ‘left’ >>
 gvs [argsK_def,stepK_def,liftK_def,headD_def,tailD_def,ret_def,fail_def] >>
 metis_tac [SIMP_RULE (srw_ss()) [] (Q.INST [‘left’|->‘T’] component_soundK),
            SIMP_RULE (srw_ss()) [] (Q.INST [‘left’|->‘F’] component_soundK)]
QED
Definition inferBoundK_def:
 (inferBoundK r (Lit v) = ExactV v) ∧
 (inferBoundK r (More a b) = PairV (inferBoundK r a) (inferBoundK r b)) ∧
 (inferBoundK r (Prim ConsK (More a (More b (Lit Nil)))) = PairV (inferBoundK r a) (inferBoundK r b)) ∧
 (inferBoundK r (Var i) = ExactV (case ALOOKUP r i of SOME v => v | NONE => Sym i)) ∧
 (inferBoundK r (Prim HdK (More a (Lit Nil))) = componentK T (inferBoundK r a)) ∧
 (inferBoundK r (Prim TlK (More a (Lit Nil))) = componentK F (inferBoundK r a)) ∧
 (inferBoundK r e = AnyV)
End
Theorem bound_soundK:
 ∀r e n w v t. evalK q n r e w = (OK v,t) ⇒ satC (inferBoundK r e) v
Proof
 ho_match_mp_tac inferBoundK_ind >> rpt conj_tac >> rpt gen_tac >> simp [inferBoundK_def,satC_def] >>
 rpt strip_tac >> TRY (metis_tac [ok_litC] >> NO_TAC) >>
 TRY (drule ok_more >> metis_tac [] >> NO_TAC) >>
 TRY (Cases_on ‘n’ >> fs [evalK_def] >> Cases_on ‘ALOOKUP r i’ >> gvs [] >> NO_TAC) >>
 TRY (irule (SIMP_RULE (srw_ss()) [] (Q.INST [‘left’|->‘T’] project_boundK)) >> metis_tac [] >> NO_TAC) >>
 TRY (irule (SIMP_RULE (srw_ss()) [] (Q.INST [‘left’|->‘F’] project_boundK)) >> metis_tac [] >> NO_TAC) >>
 drule (SIMP_RULE std_ss [] (Q.INST [‘flag’|->‘T’] ok_build)) >> metis_tac []
QED
Definition retBoundK_def:
 retBoundK r ps rest x y ⇔ values6 ps x y ∧ satC (inferBoundK r rest) y
End
Theorem ansBoundK:
 ans6 R (values6 ps) x y ∧ (∀v w. y = (OK v,w) ⇒ satC (inferBoundK r rest) v) ⇒
 ans6 R (retBoundK r ps rest) x y
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> Cases_on ‘q’ >> Cases_on ‘q'’ >> simp [ans6_def,retBoundK_def]
QED
Theorem liftBoundK:
 vec C (values6 ps) n X (λk. evalK q k r rest t) ⇒
 vec C (retBoundK r ps rest) n X (λk. evalK q k r rest t)
Proof
 simp [vec_def,follows_def] >> rpt strip_tac >> res_tac >>
 metis_tac [ansBoundK,bound_soundK,LESS_EQ_REFL]
QED
Theorem dispatchBoundK:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timed C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferBoundK r rest) (enc (prune ps vs)) ⇒ timed C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timed C p q (SUC n) l (Named i args) r (Named j rest)
Proof
 rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM vec_eq] >>
 ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘retBoundK r ps rest’ >> conj_tac
 >- (irule liftBoundK >> irule prune_run6 >> metis_tac [timed_def]) >>
 simp [retBoundK_def,values6_def,vec_eq] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []
QED
val _=export_theory();
