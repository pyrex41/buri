open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory AllocationIRTheory TreeHTheory ContextualJTheory;
val _=new_theory "FreshJ";
(* The private slot forces a fresh allocation when specialization removed
   the last source capture. Its read is sequenced before the body. *)
Definition absJ_def:
 absJ x P l t a b ⇔ absH x P l t a b ∨
 ∃site i u v z. x=Sym i ∧ z ≠ i ∧
 a=Lam site (SOME i) u ∧ b=Local z (Lit (Num 0)) (Lam site (SOME i) (SeqK (Var z) v)) ∧
 captures (SOME i) u l ≠ [] ∧
 ∀w. P ((i,w)::captures (SOME i) u l)
       ((i,w)::captures (SOME i) (SeqK (Var z) v) ((z,Num 0)::t)) u v
End
Theorem abstractionJ:
 (∀l r a b. P l r a b ⇒ certEnv p q N l a r b) ∧ absJ x P l t a b ⇒
 certEnv p q N l a t b
Proof
 simp [absJ_def,absH_def] >> rpt strip_tac >> gvs []
 >- (irule certEnv_lambda >> metis_tac []) >>
 irule certEnv_slot >> irule certEnv_lambda >> simp [marker_live] >>
 gen_tac >> irule certEnv_read >> metis_tac []
QED
val _=export_theory();
