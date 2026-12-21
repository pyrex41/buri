open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

val _=new_theory "ShapeGap";
Definition pickBody_def:
 pickBody = Prim HdK (More (Var 57) (Lit Nil))
End
Definition packet_def:
 packet a = Prim ConsK (More a (More (eff6 (Var 36)) (Lit Nil)))
End
Theorem impure_tail:
 ¬pure5 l (More a (More (eff6 (Var 36)) (Lit Nil))) v
Proof PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def,eff6_def,args_impure]
QED
Theorem impure_packet:
 ¬pure5 l (packet a) v
Proof
 simp [packet_def] >> PURE_ONCE_REWRITE_TAC [pure5_cases] >>
 simp [leaf_def,REWRITE_RULE [packet_def] impure_tail]
QED
Theorem impure_args:
 ¬pure5 l (More (packet a) (Lit Nil)) v
Proof PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def,impure_packet]
QED
Theorem no_head:
 ¬pure5 [(57,Nil)] pickBody v
Proof
 strip_tac >> drule (Q.INST [‘p’ |-> ‘[]’] pure_run) >>
 simp [ready5_def] >> strip_tac >>
 qexistsl_tac [‘SUC (SUC (SUC m))’,‘initial’] >>
 simp [pickBody_def,evalK_def,nextK_def,argsK_def,stepK_def,liftK_def,headD_def,fail_def] >> rw []
QED
Theorem body_gap:
 ¬cert6 p q N [(57,Nil)] pickBody r (Lit s)
Proof
 simp [pickBody_def] >> PURE_ONCE_REWRITE_TAC [cert6_cases] >>
 simp [REWRITE_RULE [pickBody_def] no_head] >> simp [pickBody_def,leaf_def]
QED
Theorem force_nil:
 LENGTH ps = 1 ∧ prune ps [57:num] = [57] ⇒ LIST_REL fits6 ps [Nil]
Proof
 Cases_on ‘ps’ >> simp [] >> rw [prune_def] >> gvs [fits6_def,prune_def]
QED
Theorem no_graph:
 ALOOKUP p i = SOME ([57],pickBody) ∧ ALOOKUP q j = SOME ([57],Lit s) ∧
 closed6 p q N ⇒
 ¬cert6 p q N l (Named i (More (packet a) (Lit Nil))) r
                (Named j (More (packet b) (Lit Nil)))
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [cert6_cases] >>
 simp [leaf_def,named_impure,impure_args] >>
 rpt strip_tac >> gvs [closed6_def] >> disj2_tac >> TRY disj2_tac >> qexists_tac ‘[Nil]’ >> TRY (conj_tac >- metis_tac [force_nil]) >> simp [] >> metis_tac [body_gap]
QED
val _=export_theory();




