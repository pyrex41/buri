open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory GenerateTheory InlineTheory ClockTheory;
val _=new_theory "Link";
Type addressBook = “:(datum # num) list”
Definition resolves_def:
 resolves (tab:addressBook) x i ⇔ ALOOKUP tab x = SOME i
End
Theorem first_key:
 resolves ((k,i)::rest) k i
Proof simp [resolves_def,ALOOKUP_def]
QED
Theorem skip_key:
 x ≠ k ⇒ resolves rest x i ⇒ resolves ((k,j)::rest) x i
Proof simp [resolves_def,ALOOKUP_def]
QED
Theorem functional_key:
 resolves tab x i ∧ resolves tab x j ⇒ i = j
Proof rw [resolves_def] >> fs []
QED
Definition paramsD_def:
 (paramsD [] = Nil) ∧ (paramsD (x::xs) = Cell (Sym x) (paramsD xs))
End
Definition opTag_def:
 (opTag HdK=19:num) ∧ (opTag TlK=20) ∧ (opTag PairK=37) ∧
 (opTag NumK=58) ∧ (opTag ConsK=7) ∧ (opTag EqK=17) ∧
 (opTag AddK=29) ∧ (opTag SubK=62) ∧ (opTag MulK=63) ∧
 (opTag LtK=16) ∧ (opTag PerformK=43) ∧ (opTag RaiseK=23) ∧
 (opTag _=1000001)
End
Inductive relates:
[~var:] relates tab (Var x) (Sym x)
[~quote:] relates tab (Quoted value) (Cell (Sym 8) (Cell value Nil))
[~empty:] relates tab (Lit Nil) Nil
[~more:] relates tab e a ∧ relates tab es aa ⇒ relates tab (More e es) (Cell a aa)
[~prim:] relates tab es aa ∧ opTag p = t ⇒ relates tab (Prim p es) (Cell (Sym t) aa)
[~view:] relates tab e a ⇒ relates tab (View e) (Cell (Sym 38) (Cell pat (Cell a Nil)))
[~edge:] resolves tab key i ∧ relates tab es aa ∧ MEM reason [32;72;82] ⇒
  relates tab (Edge i es) (Cell (Sym 39) (Cell key (Cell aa (Cell (Sym reason) Nil))))
[~invoke:] relates tab e a ∧ relates tab es aa ⇒
  relates tab (Invoke e es) (Cell (Sym 126) (Cell a aa))
[~seq:] relates tab e a ∧ relates tab d b ⇒
  relates tab (SeqK e d) (Cell (Sym 134) (Cell a (Cell b Nil)))
[~cond:] relates tab e a ∧ relates tab d b ∧ relates tab l c ⇒
  relates tab (IfK e d l) (Cell (Sym 15) (Cell a (Cell b (Cell c Nil))))
[~lam:] relates tab e a ⇒
  relates tab (Lam site (SOME x) e) (Cell (Sym 42) (Cell (Sym x) (Cell a Nil)))
End
Inductive rowsD:
[~nil:] rowsD tab [] n Nil []
[~cons:] resolves tab key i ∧ paramsD ps = args ∧ relates tab e a ∧ rowsD tab book (SUC i) ds rows ⇒
  rowsD tab ((key,i)::book) i (Cell (Cell key (Cell args (Cell a Nil))) ds) ((i,ps,e)::rows)
End
Definition linked_def:
 linked raw entry ir ⇔ ∃tab key ds.
    raw = Cell key (Cell ds Nil) ∧ resolves tab key entry ∧
    rowsD tab tab 0 ds ir
End
Theorem link_intro:
 resolves tab key entry ⇒ rowsD tab tab 0 ds ir ⇒
 linked (Cell key (Cell ds Nil)) entry ir
Proof simp [linked_def] >> metis_tac []
QED
Theorem run_stage:
 (∀n. normal n p i 1 (run prog n path)) ⇒
 (∀n d. run prog n path [d] unused = run src n srcpath [s;d] unused) ⇒
 yields (λn. run src n srcpath [s;x] unused) v ⇒
 ∀w. ∃b h. frame F w h ∧ h.events = w.events ∧
   ∀m. b ≤ m ⇒ goK p i [x] m w = (OK v,h)
Proof strip_tac >> strip_tac >> strip_tac >> irule produce >> qexistsl_tac [‘path’,‘prog’] >> simp []
QED
val _=export_theory();
