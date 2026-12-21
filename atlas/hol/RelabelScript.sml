open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory
 MachineTheory HeapTheory WorldBijectionTheory;
val _=new_theory "Relabel";
Definition addr_def:
 addr (f:num->num) i = if i MOD 2 = 0 then 2 * f (i DIV 2) else i
End
Definition faithful_def:
 faithful (f:num->num) ⇔ ∀i j. f i = f j ⇒ i=j
End
Definition graph_def:
 graph f i j ⇔ addr f i = j
End
Theorem address_cases[simp]:
 addr f (2*i) = 2*f i ∧ addr f (2*i+1) = 2*i+1
Proof
 simp [addr_def]
QED
Theorem graph_bij:
 faithful f ⇒ bij (graph f)
Proof
 simp [faithful_def,bij_def,graph_def] >> rpt strip_tac >> gvs [] >>
 ‘∀x:num. ∃y. x = 2*y ∨ x = 2*y+1’ by (gen_tac >> qexists_tac ‘x DIV 2’ >> mp_tac (SPEC “x:num” (MATCH_MP DIVISION (DECIDE “0<2:num”))) >> decide_tac) >>
 qpat_assum ‘∀x:num. ∃y. _’ (qspec_then ‘i’ strip_assume_tac) >>
 qpat_x_assum ‘∀x:num. ∃y. _’ (qspec_then ‘k’ strip_assume_tac) >>
 gvs [] >> eq_tac >> strip_tac >> TRY (pop_assum (mp_tac o AP_TERM “λn:num. n MOD 2”) >> simp [] >> NO_TAC) >> metis_tac []
QED
Definition rd_def:
 (rd f (Proc i) = Proc (addr f i)) ∧
 (rd f (Cell a b) = Cell (rd f a) (rd f b)) ∧ (rd f x = x)
End
Theorem rd_related:
 ∀x. related (graph f) x (rd f x)
Proof Induct >> simp [rd_def,related_rules,graph_def] >> metis_tac [related_proc,graph_def]
QED
Theorem rd_equal:
 faithful f ⇒ (rd f x = rd f y ⇔ x = y)
Proof metis_tac [preserves_alias,rd_related,graph_bij]
QED
Definition re_def:
 (re f (Lit x) = Lit (rd f x)) ∧ (re f (Quoted x) = Quoted (rd f x)) ∧
 (re f (Var i) = Var i) ∧ (re f (Local i a b) = Local i (re f a) (re f b)) ∧
 (re f (IfK g a b) = IfK (re f g) (re f a) (re f b)) ∧
 (re f (SeqK a b) = SeqK (re f a) (re f b)) ∧
 (re f (Trap a b) = Trap (re f a) (re f b)) ∧
 (re f (Lam s v a) = Lam (f s) v (re f a)) ∧
 (re f (More a b) = More (re f a) (re f b)) ∧
 (re f (Invoke a b) = Invoke (re f a) (re f b)) ∧
 (re f (Enter x y) = Enter (rd f x) (rd f y)) ∧
 (re f (Prim k a) = Prim k (re f a)) ∧
 (re f (Named i a) = Named i (re f a)) ∧
 (re f (Edge i a) = Edge i (re f a)) ∧
 (re f (View a) = View (re f a))
End
Definition renv_def:
 renv f (l:envK) = MAP (λ(i,v). (i,rd f v)) l
End
Definition rprog_def:
 rprog f (p:functions) = MAP (λ(i,vs,a). (i,vs,re f a)) p
End
Definition rwld_def:
 rwld f w = <| supply := w.supply; globals := renv f w.globals; events := MAP (rd f) w.events;
   heap := MAP (λ(i,v,a,l). (addr f i,v,re f a,renv f l)) w.heap |>
End
Definition rs_def:
 (rs f Timeout = Timeout) ∧ (rs f (OK x) = OK (rd f x)) ∧ (rs f (Fault x) = Fault (rd f x))
End
Definition rr_def:
 rr f (s,w) = (rs f s,rwld f w)
End
val _=export_theory();




