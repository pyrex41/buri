open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;
open BackEdge4Theory GuardedTheory;
val _=new_theory "Gap5";
Theorem perform_changes:
 ¬(∀w. stepK PerformK xs w = (OK u,w))
Proof
 strip_tac >> first_x_assum (qspec_then ‘initial’ mp_tac) >>
 Cases_on ‘xs’ >> simp [stepK_def,bad_def] >> Cases_on ‘t’ >>
 simp [stepK_def,bad_def,effect_def,liftK_def,initial_def] >> Cases_on ‘t'’ >> simp [stepK_def,bad_def]
QED
Theorem perform_impure:
 ¬pure5 l (Prim PerformK a) v
Proof
 PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def] >> metis_tac [perform_changes]
QED
Theorem args_impure:
 ¬pure5 l (More (Prim PerformK a) b) v
Proof
 PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def,perform_impure]
QED
Theorem named_impure:
 ¬pure5 l (Named i a) v
Proof
 PURE_ONCE_REWRITE_TAC [pure5_cases] >> simp [leaf_def]
QED
Theorem inter_gap:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧ LENGTH xs ≠ LENGTH ys ⇒
 ¬cert5 p q N l (Named i (More (Prim PerformK e) rest)) r (Named j f)
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [cert5_cases] >>
 simp [leaf_def,named_impure,args_impure] >> metis_tac [optionTheory.SOME_11]
QED
val _=export_theory();


