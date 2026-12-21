open HolKernel Parse boolLib bossLib listTheory arithmeticTheory SpecializeTheory MachineTheory ClockTheory InlineTheory;
val _ = new_theory "Generate";
Definition yields_def:
 yields (f:num -> answer) v ⇔ ∃b. ∀n. b ≤ n ⇒ f n = ret v
End
Theorem pure_y:
 a = ret x ⇒ yields (λn. a) x
Proof simp [yields_def]
QED
Theorem bind_y:
 yields a x ⇒ yields (λn. k n x) y ⇒ yields (λn. bind (a n) (k n)) y
Proof
 rw [yields_def] >> qexists_tac ‘b+b'’ >> rw [] >>
 ‘b ≤ n ∧ b' ≤ n’ by decide_tac >> simp [bind_ret]
QED
Theorem branch_y:
 (g = Sym 1 ⇒ yields a v ⇒ yields (λn. branch g (a n) (b n)) v) ∧
 (g = Sym 0 ⇒ yields b v ⇒ yields (λn. branch g (a n) (b n)) v)
Proof simp [branch_def,yields_def]
QED
Theorem delay_y:
 (∀n. run p (SUC n) i xs unused = f n) ⇒ yields f v ⇒
 yields (λn. run p n i xs unused) v
Proof rw [yields_def] >> qexists_tac ‘SUC b’ >> Cases >> simp []
QED
Theorem produce:
 (∀n. normal n p i 1 (run prog n path)) ⇒
 yields (λn. run prog n path [x] unused) v ⇒
 ∀w. ∃b h. frame F w h ∧ h.events = w.events ∧
            ∀m. b ≤ m ⇒ goK p i [x] m w = (OK v,h)
Proof
 simp [yields_def,normal_def] >> rpt strip_tac >>
 first_x_assum (qspecl_then [‘b’,‘[x]’,‘w’] mp_tac) >>
 simp [bounds_def,same_def,ret_def] >> strip_tac >> Cases_on ‘r’ >>
 fs [] >> metis_tac []
QED
Theorem eq_y:
 (x = y ⇒ equalD x y = ret (Sym 1)) ∧ (x ≠ y ⇒ equalD x y = ret (Sym 0))
Proof simp [equalD_def,truth_def]
QED
Theorem neq_y:
 (a ≠ c ⇒ Cell a b ≠ Cell c d) ∧ (b ≠ d ⇒ Cell a b ≠ Cell c d)
Proof simp [] >> metis_tac []
QED
val _=export_theory();
