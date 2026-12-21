open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory HeapTheory Pure5Theory Checked5Theory RawTheory ActiveKeysTheory AllocationKeysTheory Slots4Theory BodyTheory; val _=new_theory "Sites5";
Theorem wrap5:
 expect4 s l (Lam i arg a) ∧ live4 l r (wrap4 i arg a b) ∧
 (∀x. MEM x (used b) ⇒ MEM x (used a)) ∧
 (∀u t. expect4 (mask4 s arg) u a ∧ live4 u t b ⇒ cert5 p q N u a t b) ⇒
 cert5 p q N l (Lam i arg a) r (wrap4 i arg a b)
Proof
 strip_tac >>
 ‘∀v. cert5 p q N (extend4 arg v (captures arg a l)) a
        (extend4 arg v (cap4 arg a b r)) (inner4 arg a b)’ by
   (gen_tac >> rw [inner4_def] >> TRY (irule cert5_read) >>
    metis_tac [capture_source,capture_target]) >>
 ‘((captures arg a l = []) ⇔ (cap4 arg a b r = []))’ by metis_tac [cap_class] >>
 ‘cert5 p q N l (Lam i arg a) (env4 arg a b r) (Lam i arg (inner4 arg a b))’ by
   (Cases_on ‘arg’ >> fs [cap4_def,extend4_def] >> metis_tac [cert5_lambda,cert5_thunk]) >>
 rw [wrap4_def] >> fs [env4_def,inner4_def] >> metis_tac [cert5_slot]
QED

Definition site5_def:
 site5 (registry:datum list) path = THE (INDEX_OF path registry)
End
Theorem site_lookup:
 MEM path registry ⇒ INDEX_OF path registry = SOME (site5 registry path)
Proof
 simp [site5_def] >> Cases_on ‘INDEX_OF path registry’ >> simp [] >> metis_tac [INDEX_OF_eq_NONE]
QED
Theorem site_unique:
 MEM path registry ∧ MEM other registry ⇒ (site5 registry path = site5 registry other ⇔ path = other)
Proof metis_tac [site_lookup,INDEX_OF_eq_SOME]
QED
Theorem origin_step:
 MEM path registry ∧
 expect4 s l (Lam (site5 registry path) (SOME v) a) ∧
 live4 l r (wrap4 (site5 registry path) (SOME v) a b) ∧
 (∀x. MEM x (used b) ⇒ MEM x (used a)) ∧
 (∀u t. expect4 (mask4 s (SOME v)) u a ∧ live4 u t b ⇒ cert5 p q N u a t b) ⇒
 ∃i. INDEX_OF path registry = SOME i ∧
 acalls [F;T;F;F;F] [pol;Sym v;path;Cell body evdata]
  (Cell (enc [Sym 167;quoteD (enc [pol;path]);Sym v;body])
        (enc [Sym 175;path;pol;evdata])) ∧
 cert5 p q N l (Lam i (SOME v) a) r (wrap4 i (SOME v) a b)
Proof
 strip_tac >> qexists_tac ‘site5 registry path’ >> simp [site_lookup,emit_origin] >>
 metis_tac [wrap5]
QED
val _=export_theory();

