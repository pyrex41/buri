open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory;
open WorldLogicTheory;
val _=new_theory "AllocationIR";
Datatype:
 policy = Shared datum | Fresh datum
End
Definition handleOf_def:
 (handleOf (ids:datum -> num) (Shared site) w = 2 * ids site) ∧
 (handleOf ids (Fresh site) w = 2 * w.supply + 1)
End
Definition advance_def:
 (advance (Shared site) w = w.supply) ∧
 (advance (Fresh site) w = SUC w.supply)
End
Definition allocate_def:
 allocate ids mode (a:savedK) w =
   (OK (Proc (handleOf ids mode w)),
    w with <| supply := advance mode w; heap := (handleOf ids mode w,a)::w.heap |>)
End
Definition reserved_def:
 reserved f g R w t ⇔
 ∀i j. R i j ⇒
 (∃s. i = 2 * (f:datum->num) s ∧ j = 2 * (g:datum->num) s) ∨
 (∃k l. i = 2*k+1 ∧ j = 2*l+1 ∧ k < w.supply ∧ l < t.supply)
End
Definition uniqueSites_def:
 uniqueSites (f:datum->num) ⇔ ∀s z. f s = f z ⇒ s = z
End
Theorem initial_reservation:
 reserved f g (λi j. F) initial initial
Proof simp [reserved_def]
QED
Theorem address_compatible:
 uniqueSites f ∧ uniqueSites g ∧ reserved f g R w t ⇒
 compatible R (handleOf f mode w) (handleOf g mode t)
Proof
 simp [reserved_def,compatible_def,uniqueSites_def] >> rpt strip_tac >>
 res_tac >> Cases_on ‘mode’ >> gvs [handleOf_def] >>
 simp [prove (“∀x y:num. 2*x+1 ≠ 2*y ∧ 2*y ≠ 2*x+1”,rpt strip_tac >> pop_assum (mp_tac o AP_TERM “EVEN”) >> simp [GSYM ADD1,EVEN,EVEN_MULT])] >> metis_tac []
QED
Theorem reservation_grows:
 reserved f g R w t ⇒
 reserved f g (join R (handleOf f mode w) (handleOf g mode t))
  (SND (allocate f mode a w)) (SND (allocate g mode b t))
Proof
 Cases_on ‘mode’ >> simp [reserved_def,allocate_def,join_def,handleOf_def,advance_def] >>
 rpt strip_tac >> gvs [] >> res_tac >> gvs [] >>
 TRY (disj1_tac >> metis_tac [] >> NO_TAC) >>
 disj2_tac >> simp [] >> decide_tac
QED
Definition admissiblePair_def:
 admissiblePair p q n R a b ⇔ ∀m. m < n ⇒ future p q (kr p q m) R a b
End
Theorem allocate_related:
 kr p q n R w t ∧ reserved f g R w t ∧ uniqueSites f ∧ uniqueSites g ∧
 admissiblePair p q n (join R (handleOf f mode w) (handleOf g mode t)) a b ⇒
 ∃S. grows R S ∧
   reserved f g S (SND (allocate f mode a w)) (SND (allocate g mode b t)) ∧
   kr p q n S (SND (allocate f mode a w)) (SND (allocate g mode b t)) ∧
   statusR S (FST (allocate f mode a w)) (FST (allocate g mode b t))
Proof
 strip_tac >> qexists_tac ‘join R (handleOf f mode w) (handleOf g mode t)’ >>
 simp [join_extends,reservation_grows] >> simp [allocate_def,statusR_def,related_proc,join_extends] >>
 irule kr_install >> fs [admissiblePair_def,address_compatible]
QED
Theorem shared_stable:
 FST (allocate f (Shared s) a w) = FST (allocate f (Shared s) b t)
Proof simp [allocate_def,handleOf_def]
QED
Theorem fresh_distinct:
 FST (allocate f (Fresh s) a w) ≠
 FST (allocate f (Fresh s) b (SND (allocate f (Fresh s) a w)))
Proof simp [allocate_def,handleOf_def,advance_def]
QED
Theorem shared_separate:
 uniqueSites f ∧ s ≠ z ⇒
 FST (allocate f (Shared s) a w) ≠ FST (allocate f (Shared z) b t)
Proof simp [allocate_def,handleOf_def,uniqueSites_def] >> metis_tac []
QED




Theorem closed_site:
 captures arg b env = [] ⇒
 closeK (f site) arg b env w = allocate f (Shared site) (arg,b,[]) w
Proof simp [captures_def,used_def,closeK_def,allocate_def,handleOf_def,advance_def] >> rw []
QED
Theorem captured_site:
 captures arg b env ≠ [] ⇒
 closeK i arg b env w = allocate f (Fresh s) (arg,b,captures arg b env) w
Proof simp [captures_def,used_def,closeK_def,allocate_def,handleOf_def,advance_def] >> rw []
QED
Theorem marker_live:
 z ≠ x ⇒ captures (SOME x) (SeqK (Var z) b) ((z,Num 0)::l) ≠ []
Proof simp [captures_def,used_def]
QED
Theorem fresh_lower:
 z ≠ x ⇒
 closeK i (SOME x) (SeqK (Var z) b) ((z,Num 0)::l) w =
 allocate f (Fresh s)
  (SOME x,SeqK (Var z) b,captures (SOME x) (SeqK (Var z) b) ((z,Num 0)::l)) w
Proof metis_tac [marker_live,captured_site]
QED
Theorem identity_pair:
 admissiblePair p q n R (SOME x,Var x,l) (SOME y,Var y,r)
Proof
 simp [admissiblePair_def,future_def,computation_def,resumeK_def] >>
 rpt strip_tac >> rename1 ‘FST (evalK _ k _ _ _) ≠ Timeout’ >>
 Cases_on ‘k’ >> gvs [evalK_def] >> qexists_tac ‘SUC 0’ >>
 simp [finishR_def,evalK_def] >> qexists_tac ‘S'’ >> simp [statusR_def,grows_def]
QED

val _=export_theory();
