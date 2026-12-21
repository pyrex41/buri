open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory CoreReadTheory UniversalTheory DepthTheory;
val _=new_theory "Front";
(* Parsed forms. Local is let, View is ls over a More spine, Edge 1..4
   select b, c, e and fifth. These constructors disappear before execution. *)
Definition tails_def:
 (tails 0 a = a) ∧
 (tails (SUC n) a = Prim TlK (More (tails n a) (Lit Nil)))
End
Definition listing_def:
 (listing (More h t) = mk h (listing t)) ∧
 (listing _ = Quoted Nil)
End
Definition expand_def:
 (expand (Local x a b) = Invoke (Lam 0 (SOME x) (expand b)) (More (expand a) (Lit Nil))) ∧
 (expand (View xs) = listing (expand xs)) ∧
 (expand (Edge n a) = Prim HdK (More (tails n (expand a)) (Lit Nil))) ∧
 (expand (More a b) = More (expand a) (expand b)) ∧
 (expand (IfK a b c) = IfK (expand a) (expand b) (expand c)) ∧
 (expand (SeqK a b) = SeqK (expand a) (expand b)) ∧
 (expand (Invoke a b) = Invoke (expand a) (expand b)) ∧
 (expand (Lam i v b) = Lam i v (expand b)) ∧
 (expand (Named i a) = Named i (expand a)) ∧
 (expand (Prim op a) = Prim op (expand a)) ∧
 (expand a = a)
End
Definition argc_def:
 (argc (More a b) = SUC (argc b)) ∧ (argc _ = 0)
End
Definition valid_def:
 (valid (p:functions) vs (Var x) ⇔ MEM x vs) ∧
 (valid p vs (More a b) ⇔ valid p vs a ∧ valid p vs b) ∧
 (valid p vs (IfK g a b) ⇔ valid p vs g ∧ valid p vs a ∧ valid p vs b) ∧
 (valid p vs (SeqK a b) ⇔ valid p vs a ∧ valid p vs b) ∧
 (valid p vs (Invoke a b) ⇔ argc b = 1 ∧ valid p vs a ∧ valid p vs b) ∧
 (valid p vs (Lam i (SOME v) b) ⇔ valid p (v::vs) b) ∧
 (valid p vs (Named i a) ⇔ valid p vs a ∧
  (case ALOOKUP p i of NONE => F | SOME (ps,b) => LENGTH ps = argc a)) ∧
 (valid p vs (Prim op a) ⇔ valid p vs a ∧
  argc a = if MEM op [HdK;TlK;PairK;NumK;RaiseK;PerformK] then 1 else 2) ∧
 (valid p vs _ ⇔ T)
End
Definition exposed_def:
 (exposed x (Var v) ⇔ x=v) ∧
 (exposed x (Lam i arg b) ⇔ arg ≠ SOME x ∧ exposed x b) ∧
 (exposed x (More a b) ⇔ exposed x a ∨ exposed x b) ∧
 (exposed x (IfK a b c) ⇔ exposed x a ∨ exposed x b ∨ exposed x c) ∧
 (exposed x (SeqK a b) ⇔ exposed x a ∨ exposed x b) ∧
 (exposed x (Invoke a b) ⇔ (a ≠ Var x ∧ exposed x a) ∨ exposed x b) ∧
 (exposed x (Named i a) ⇔ exposed x a) ∧
 (exposed x (Prim op a) ⇔ exposed x a) ∧
 (exposed x _ ⇔ F)
End
Definition flags_def:
 flags (p:functions) i = case ALOOKUP p i of NONE => [] | SOME (xs,b) =>
 MAP (λx. exposed x b) xs
End
Definition keep_def:
 keep vs orig l =
 case FIND (λx. MEM x (used orig)) vs of NONE => l
 | SOME x => Invoke (Lam 0 (SOME x) l) (More (Var x) (Lit Nil))
End
Definition pin_def:
 (pin p vs esc fs (Lam i v b) =
   let l = Lam i v (pin p (THE v::vs) T [] b) in
   if esc then keep vs (Lam i v b) l else l) ∧
 (pin p vs esc fs (Named i a) = Named i (pin p vs T (flags p i) a)) ∧
 (pin p vs esc fs (More a b) =
   More (pin p vs (fs=[] ∨ HD fs) [] a) (pin p vs T (if fs=[] then [] else TL fs) b)) ∧
 (pin p vs esc fs (IfK g a b) =
   IfK (pin p vs T [] g) (pin p vs T [] a) (pin p vs T [] b)) ∧
 (pin p vs esc fs (Invoke a b) = Invoke (pin p vs F [] a) (pin p vs T [] b)) ∧
 (pin p vs esc fs (Prim op a) = Prim op (pin p vs T [] a)) ∧
 (pin p vs esc fs (SeqK a b) = SeqK (pin p vs T [] a) (pin p vs T [] b)) ∧
 (pin p vs esc fs a = a)
End
Theorem pin_core:
 ∀e t vs esc fs. core t e ⇒ core t (pin p vs esc fs e)
Proof
 Induct >> simp [core_def,pin_def] >> rw [keep_def] >>
 TRY CASE_TAC >> simp [core_def]
QED
Definition rows_def:
 rows f (ds:functions) = MAP (λ(i,ps,b). (i,ps,f ps b)) ds
End
Theorem lookup_rows:
 ∀ds. ALOOKUP (rows f ds) i =
 OPTION_MAP (λ(ps,b). (ps,f ps b)) (ALOOKUP ds i)
Proof
 Induct >> simp [rows_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [rows_def] >> rw []
QED
Theorem lookup_labels:
 ∀ds n. OPTION_MAP FST (ALOOKUP (labels n ds) i) = OPTION_MAP FST (ALOOKUP ds i)
Proof
 Induct >> simp [labels_def] >> gen_tac >> PairCases_on ‘h’ >>
 rw [labels_def]
QED
Definition pinned_def:
 pinned p = rows (λvs b. pin p vs T [] b) p
End
Theorem pinned_entries:
 ∀ds. entries ds ⇒ entries (rows (λvs b. pin p vs T [] b) ds)
Proof
 Induct >> simp [entries_def,rows_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [entries_def,rows_def] >> simp [pin_core]
QED
Definition admissible_def:
 admissible p ⇔ entries p ∧ ALL_DISTINCT (MAP FST p) ∧
 (∃u v b. ALOOKUP p 2 = SOME ([u;v],b)) ∧
 EVERY (λ(i,vs,b). ALL_DISTINCT vs ∧ valid p vs b) p
End
Definition sourceD_def:
 sourceD ds = let p=rows (λvs b. expand b) ds in
  if admissible p then SOME (rawCode (pinned p)) else NONE
End
Theorem frontend:
 sourceD ds = SOME d ⇒
 let p=rows (λvs b. expand b) ds in
  admissible p ∧ unpack d = pinned p ∧ table d = labels 0 (pinned p) ∧ conform d
Proof
 simp [sourceD_def] >> strip_tac >> gvs [] >>
 qabbrev_tac ‘p=rows (λvs b. expand b) ds’ >>
 ‘entries (pinned p)’ by metis_tac [admissible_def,pinned_def,pinned_entries] >>
 simp [table_read,raw_entry,conform_def] >>
 qpat_x_assum ‘admissible p’ (strip_assume_tac o REWRITE_RULE [admissible_def]) >>
 ‘OPTION_MAP FST (ALOOKUP (labels 0 (pinned p)) 2) = SOME [u;v]’
 by (PURE_REWRITE_TAC [lookup_labels] >> simp [pinned_def,lookup_rows]) >>
 Cases_on ‘ALOOKUP (labels 0 (pinned p)) 2’ >> fs [] >>
 PairCases_on ‘x’ >> gvs [] >> metis_tac []
QED



Theorem universal_source:
 ∀ds d s x w obs m. sourceD ds = SOME d ⇒
 runD genD d (m+27) w = (OK (compilerD d),w) ∧
 runD (compilerD d) s (m+27) w = (OK (residual d s),w) ∧
 ((∃k. FST (runD (residual d s) x k w) ≠ Timeout ∧
       obs = observeK (runD (residual d s) x k w)) ⇔
  completes (labels 0 (pinned (rows (λvs b. expand b) ds))) 2 [s;x] w obs)
Proof
 rpt strip_tac >>
 drule frontend >> simp [] >> strip_tac >>
 simp [genD_def,compilerD_def,self_apply,completion]
QED
val _=export_theory();
