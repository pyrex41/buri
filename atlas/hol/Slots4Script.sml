open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open rich_listTheory GuardedTheory AutoEscapeTheory BodyTheory;

val _=new_theory "Slots4";
Definition inner4_def:
 inner4 arg a b = if fresh4 arg a then SeqK (Var (slot4 arg b)) b else b
End
Definition env4_def:
 env4 arg a b r = if fresh4 arg a then (slot4 arg b,Num 0)::r else r
End
Definition cap4_def:
 cap4 arg a b r = captures arg (inner4 arg a b) (env4 arg a b r)
End
Definition extend4_def:
 (extend4 NONE v (l:envK) = l) ∧
 (extend4 (SOME x) v l = (x,v)::l)
End
Theorem cap_lookup:
 MEM x (used b) ∧ SOME x ≠ arg ⇒ ALOOKUP (cap4 arg a b r) x = ALOOKUP r x
Proof
 rw [cap4_def,inner4_def,env4_def] >> TRY (metis_tac [filtered_slot] >> NO_TAC) >>
 ‘MEM x (used (SeqK (Var (slot4 arg b)) b))’ by simp [used_def] >>
 drule_all (GEN_ALL filtered_slot) >> simp [ALOOKUP_def] >> metis_tac [slot_fresh]
QED
Theorem cap_class:
 expect4 s l (Lam i arg a) ∧ (∀x. MEM x (used b) ⇒ MEM x (used a)) ⇒
 ((captures arg a l = []) ⇔ (cap4 arg a b r = []))
Proof
 Cases_on ‘fresh4 arg a’
 >- (strip_tac >> drule_all nonempty4 >> simp [cap4_def,inner4_def,env4_def,captures_def,used_def,slot_fresh]) >>
 simp [fresh4_def,used_def] >> strip_tac >>
 ‘used (Lam 0 arg b) = []’ by
   (Cases_on ‘used (Lam 0 arg b)’ >> simp [] >>
    ‘MEM h (used (Lam 0 arg b))’ by simp [] >>
    ‘¬MEM h (used (Lam 0 arg a))’ by fs [fresh4_def] >>
    fs [used_def,MEM_FILTER] >> metis_tac []) >>
 fs [cap4_def,inner4_def,env4_def,captures_def,fresh4_def]
QED
Theorem capture_source:
 expect4 s l (Lam i arg a) ⇒
 expect4 (mask4 s arg) (extend4 arg v (captures arg a l)) a
Proof
 Cases_on ‘arg’ >> simp [expect4_def,used_def,extend4_def,mask4_def,MEM_FILTER,ALOOKUP_def] >>
 rw [] >> metis_tac [filtered_slot,optionTheory.SOME_11,optionTheory.NOT_SOME_NONE]
QED
Theorem capture_target:
 live4 l r (wrap4 i arg a b) ∧ (∀x. MEM x (used b) ⇒ MEM x (used a)) ⇒
 live4 (extend4 arg v (captures arg a l)) (extend4 arg v (cap4 arg a b r)) b
Proof
 Cases_on ‘arg’ >> simp [live4_def,wrap_used,extend4_def,ALOOKUP_def] >>
 rw [] >> metis_tac [filtered_slot,cap_lookup,optionTheory.SOME_11,optionTheory.NOT_SOME_NONE]
QED
Theorem wrap_certificate:
 expect4 s l (Lam i arg a) ∧ live4 l r (wrap4 i arg a b) ∧
 (∀x. MEM x (used b) ⇒ MEM x (used a)) ∧
 (∀u t. expect4 (mask4 s arg) u a ∧ live4 u t b ⇒ cert4 p q N u a t b) ⇒
 cert4 p q N l (Lam i arg a) r (wrap4 i arg a b)
Proof
 strip_tac >>
 ‘∀v. cert4 p q N (extend4 arg v (captures arg a l)) a
        (extend4 arg v (cap4 arg a b r)) (inner4 arg a b)’ by
   (gen_tac >> rw [inner4_def] >> TRY (irule cert4_read) >>
    metis_tac [capture_source,capture_target]) >>
 ‘((captures arg a l = []) ⇔ (cap4 arg a b r = []))’ by metis_tac [cap_class] >>
 ‘cert4 p q N l (Lam i arg a) (env4 arg a b r) (Lam i arg (inner4 arg a b))’ by
   (Cases_on ‘arg’ >> fs [cap4_def,extend4_def] >> metis_tac [cert4_lambda,cert4_thunk]) >>
 rw [wrap4_def] >> fs [env4_def,inner4_def] >> metis_tac [cert4_slot]
QED
val _=export_theory();

