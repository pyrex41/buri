open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 HeapTheory ClosureRowsTheory;
val _=new_theory "IdentityRows";

(* Complete case split, including unrelated heaps with arbitrary supply. *)
Theorem same_handle:
 FST (closeK i arg a l w) = FST (closeK j arg' b r t) ⇔
 ((captures arg a l = [] ∧ captures arg' b r = [] ∧ i = j) ∨
  (captures arg a l ≠ [] ∧ captures arg' b r ≠ [] ∧ w.supply = t.supply))
Proof
 simp [captures_def,closeK_def,used_def] >>
 rpt IF_CASES_TAC >> gvs [] >> intLib.ARITH_TAC
QED

Theorem alias_preserved:
 covered p q N ∧ shape p q N l a r b ∧ worlds (shape p q N) w t ⇒
 ∀n id. (FST (evalK p n l a w) = OK (Proc id) ⇔
         FST (evalK q n r b t) = OK (Proc id))
Proof
 strip_tac >> ‘∀n. sim (shape p q N) p q n l a r b’ by metis_tac [symbolic_row] >>
 fs [sim_def] >> gen_tac >>
 first_x_assum (qspecl_then [‘n’,‘w’,‘t’] mp_tac) >>
 Cases_on ‘evalK p n l a w’ >> Cases_on ‘evalK q n r b t’ >>
 simp [agrees_def] >> metis_tac []
QED
Theorem adaptive_row:
 covered p q N ∧ shape p q N l a r b ∧ worlds (shape p q N) w t ⇒
 ∀n ks past.
 FST (interact p ks past (evalK p n l a w)) =
 FST (interact q ks past (evalK q n r b t))
Proof
 metis_tac [shape_sealed,client_sim,symbolic_row,sim_def]
QED
val _=export_theory();

