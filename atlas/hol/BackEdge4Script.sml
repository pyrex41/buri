open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
val _=new_theory "BackEdge4";
Theorem delay_view:
 timed C p q n l a r b ∧ timed C p q (SUC n) l a r b ⇒
 timed C p q (SUC n) l (View a) r b
Proof
 rw [timed_def] >> irule tracks_delay >>
 qexists_tac ‘λk. evalK p k l a w’ >> simp [Once evalK_def] >> metis_tac [timed_def]
QED

Theorem unview4:
 evalK p (SUC n) l (View a) w = evalK p n l a w
Proof simp [Once evalK_def]
QED
Theorem drop_static:
 ALOOKUP p i = SOME (u::xs,a) ∧ leaf l x = SOME s ⇒
 evalK p (SUC k) l (Named i (More x args)) w =
 nextK (evalK p k l (View args) w) (λv h.
  if LENGTH xs = LENGTH (argsK v)
  then evalK p k ((u,s)::ZIP (xs,argsK v)) a h else bad h)
Proof
 strip_tac >> drule (GEN_ALL leaf_eval) >> strip_tac >>
 Cases_on ‘k’ >- simp [evalK_def,nextK_def] >>
 simp [Once evalK_def] >> simp [Once evalK_def] >>
 Cases_on ‘n’ >- simp [evalK_def,nextK_def] >>
 Cases_on ‘evalK p (SUC n') l args w’ >> Cases_on ‘q’ >>
 simp [unview4,nextK_def,argsK_def]
QED
Theorem timed_drop:
 ALOOKUP p i = SOME (u::xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 leaf l x = SOME s ∧ LENGTH xs = LENGTH ys ∧
 timed C p q n l (View args) r rest ∧
 (∀vs. LENGTH vs = LENGTH xs ⇒ timed C p q n ((u,s)::ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
 timed C p q (SUC n) l (Named i (More x args)) r (Named j rest)
Proof
 rw [timed_def] >> irule tracks_step >> BETA_TAC >>
 drule_all (GEN_ALL drop_static) >> strip_tac >>
 simp [Once evalK_def] >>
 ho_match_mp_tac (GEN_ALL tracks_bind) >> BETA_TAC >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> Cases_on ‘LENGTH ys = LENGTH (argsK xs')’ >> simp [] >>
 TRY (irule tracks_const >> simp [bad_def,agrees_def] >> NO_TAC) >> metis_tac [timed_def]
QED
val _=export_theory();

