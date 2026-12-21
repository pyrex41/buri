open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open rich_listTheory GuardedTheory AutoEscapeTheory;
val _=new_theory "Body";
Type facts = “:num -> datum option”
Definition mask4_def:
 mask4 (s:facts) arg x = if SOME x = arg then NONE else s x
End
Definition expect4_def:
 expect4 (s:facts) (l:envK) a ⇔
 ∀x. MEM x (used a) ⇒ ∃v. ALOOKUP l x = SOME v ∧ (s x = NONE ∨ s x = SOME v)
End
Definition live4_def:
 live4 (l:envK) (r:envK) b ⇔ ∀x. MEM x (used b) ⇒ ALOOKUP l x = ALOOKUP r x
End
Definition fresh4_def:
 fresh4 arg a ⇔ used (Lam 0 arg a) ≠ []
End
Definition slot4_def:
 slot4 arg b = SUC (MAX_LIST (used b ++ (case arg of NONE => [] | SOME x => [x])))
End
Definition wrap4_def:
 wrap4 i arg a b =
  if fresh4 arg a then
    Local (slot4 arg b) (Lit (Num 0)) (Lam i arg (SeqK (Var (slot4 arg b)) b))
  else Lam i arg b
End
Definition test4_def:
 (test4 (s:facts) (Var x) = s x) ∧
 (test4 s (Lit v) = SOME v) ∧ (test4 s (Quoted v) = SOME v) ∧
 (test4 s _ = NONE)
End
Definition pick4_def:
 pick4 u g a b = if u = SOME (Sym 1) then a else if u = SOME (Sym 0) then b else IfK g a b
End
Definition gen4_def:
 (gen4 s (Var x) = case s x of NONE => Var x | SOME v => Lit v) ∧
 (gen4 s (Local x a b) = Local x (gen4 s a) (gen4 (mask4 s (SOME x)) b)) ∧
 (gen4 s (IfK g a b) = pick4 (test4 s g) (gen4 s g) (gen4 s a) (gen4 s b)) ∧
 (gen4 s (SeqK a b) = SeqK (gen4 s a) (gen4 s b)) ∧
 (gen4 s (Trap a b) = Trap (gen4 s a) (gen4 s b)) ∧
 (gen4 s (Lam i arg a) = wrap4 i arg a (gen4 (mask4 s arg) a)) ∧
 (gen4 s (Named f a) = Named f (gen4 s a)) ∧
 (gen4 s (Invoke a b) = Invoke (gen4 s a) (gen4 s b)) ∧
 (gen4 s (Prim opn a) = Prim opn (gen4 s a)) ∧
 (gen4 s (More a b) = More (gen4 s a) (gen4 s b)) ∧
 (gen4 s (Edge f a) = Edge f (gen4 s a)) ∧
 (gen4 s (View a) = View (gen4 s a)) ∧
 (gen4 s a = a)
End
Theorem slot_fresh:
 ¬MEM (slot4 arg b) (used b) ∧ SOME (slot4 arg b) ≠ arg
Proof
 Cases_on ‘arg’ >> simp [slot4_def,MAX_LIST_APPEND] >> rpt strip_tac >>
 imp_res_tac MAX_LIST_PROPERTY >> fs [MAX_DEF] >> rw [] >> gvs [] >> decide_tac
QED
Theorem wrap_used:
 MEM x (used (wrap4 i arg a b)) ⇔ MEM x (used b) ∧ SOME x ≠ arg
Proof
 rw [wrap4_def,used_def,MEM_FILTER,slot_fresh] >> metis_tac [slot_fresh]
QED
Theorem no_new4:
 ∀a s x. MEM x (used (gen4 s a)) ⇒ MEM x (used a)
Proof
 Induct >> simp [gen4_def,used_def,MEM_FILTER,wrap_used,pick4_def] >>
 rpt gen_tac >> REPEAT CASE_TAC >> simp [used_def] >> metis_tac []
QED
Theorem test_known:
 expect4 s l g ∧ test4 s g = SOME v ⇒ leaf l g = SOME v
Proof
 Cases_on ‘g’ >> simp [test4_def,expect4_def,used_def,leaf_def] >> rw [] >> gvs []
QED
Theorem nonempty4:
 expect4 s l (Lam i arg a) ∧ fresh4 arg a ⇒ captures arg a l ≠ []
Proof
 simp [expect4_def,fresh4_def,used_def] >> rpt strip_tac >>
 ‘∃x. MEM x (FILTER (λy. SOME y ≠ arg) (used a))’ by
 (Cases_on ‘FILTER (λy. SOME y ≠ arg) (used a)’ >> gvs [] >> metis_tac [MEM]) >>
 fs [MEM_FILTER] >> res_tac >> metis_tac [filtered_slot,ALOOKUP_def,optionTheory.NOT_NONE_SOME]
QED
val _=export_theory();


