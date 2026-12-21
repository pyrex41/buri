open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open rich_listTheory GuardedTheory AutoEscapeTheory BodyTheory;

open Slots4Theory;
val _=new_theory "Fundamental4";
Definition empty4_def:
 empty4 (x:num) = (NONE:datum option)
End
Definition program4_def:
 program4 (p:functions) = MAP (λ(i,xs,a). (i,xs,gen4 empty4 a)) p
End
Definition cycle4_def:
 cycle4 p l a r b ⇔
 ∃i xs vs. ALOOKUP p i = SOME (xs,a) ∧ LENGTH vs = LENGTH xs ∧
 l = ZIP (xs,vs) ∧ r = l ∧ b = gen4 empty4 a
End
Definition valid4_def:
 valid4 (p:functions) ⇔ ∀i xs a. ALOOKUP p i = SOME (xs,a) ⇒
  ∀x. MEM x (used a) ⇒ MEM x xs
End
Theorem program_lookup:
 ∀p. ALOOKUP (program4 p) i = OPTION_MAP (λ(xs,a). (xs,gen4 empty4 a)) (ALOOKUP p i)
Proof
 simp [program4_def] >> Induct >> simp [] >> Cases >> Cases_on ‘r’ >> rw [ALOOKUP_def]
QED
Theorem named4:
 cert4 p (program4 p) (cycle4 p) l a r b ⇒
 cert4 p (program4 p) (cycle4 p) l (Named i a) r (Named i b)
Proof
 Cases_on ‘ALOOKUP p i’ >> simp [program_lookup]
 >- (strip_tac >> irule cert4_miss >> simp [program_lookup]) >>
 Cases_on ‘x’ >> strip_tac >> irule cert4_call >> simp [program_lookup,cycle4_def] >> metis_tac []
QED
Theorem pick_certificate:
 expect4 s l g ∧
 (live4 l r h ⇒ cert4 p q N l g r h) ∧
 (live4 l r b ⇒ cert4 p q N l a r b) ∧
 (live4 l r d ⇒ cert4 p q N l c r d) ∧
 live4 l r (pick4 (test4 s g) h b d) ⇒
 cert4 p q N l (IfK g a c) r (pick4 (test4 s g) h b d)
Proof
 rw [pick4_def]
 >- metis_tac [cert4_yes,test_known]
 >- metis_tac [cert4_no,test_known]
 >> irule cert4_branch >> fs [live4_def,used_def] >> metis_tac []
QED
Theorem local_extend:
 expect4 s l (Local i a c) ∧ live4 l r (Local i b d) ⇒
 expect4 (mask4 s (SOME i)) ((i,v)::l) c ∧ live4 ((i,v)::l) ((i,v)::r) d
Proof
 simp [expect4_def,live4_def,mask4_def,used_def,MEM_FILTER,ALOOKUP_def] >>
 rw [] >> metis_tac []
QED
Theorem generate_certificate:
 ∀a s l r. expect4 s l a ∧ live4 l r (gen4 s a) ⇒
 cert4 p (program4 p) (cycle4 p) l a r (gen4 s a)
Proof
 Induct >> rpt gen_tac >> simp [gen4_def] >> strip_tac
 >- (irule cert4_value >> simp [leaf_def])
 >- (Cases_on ‘s n’ >> fs [expect4_def,live4_def,used_def] >>
     irule cert4_value >> simp [leaf_def] >> gvs [])
 >- (irule cert4_localK >> conj_tac >- metis_tac [local_extend] >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule pick_certificate >> fs [expect4_def,used_def] >> metis_tac [])
 >- (irule cert4_seq >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule cert4_trap >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule wrap_certificate >> metis_tac [no_new4])
 >- (irule named4 >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule cert4_invoke >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule cert4_prim >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule cert4_pair >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- simp [cert4_enter]
 >- (irule cert4_edge >> irule named4 >> fs [expect4_def,live4_def,used_def] >> metis_tac [])
 >- (irule cert4_value >> simp [leaf_def])
 >> irule cert4_view >> fs [expect4_def,live4_def,used_def] >> metis_tac []
QED
Theorem zip_bound4:
 ∀us vs. LENGTH vs = LENGTH us ∧ MEM x us ⇒ ∃v. ALOOKUP (ZIP (us,vs)) x = SOME v
Proof Induct >> Cases_on ‘vs’ >> simp [ALOOKUP_def] >> rw [] >> gvs []
QED
Theorem close_recursion:
 valid4 p ⇒ closed4 p (program4 p) (cycle4 p)
Proof
 rw [closed4_def,cycle4_def] >> irule generate_certificate >>
 fs [expect4_def,empty4_def,live4_def,valid4_def] >> metis_tac [zip_bound4]
QED
Theorem fundamental4:
 valid4 p ∧ expect4 s l a ∧ live4 l r (gen4 s a) ∧
 worlds (cert4 p (program4 p) (cycle4 p)) w t ⇒
 ∀ks out. replay p (λk. evalK p k l a w) ks out ⇔
 replay (program4 p) (λk. evalK (program4 p) k r (gen4 s a) t) ks out
Proof
 strip_tac >> irule clients4 >> qexists_tac ‘cycle4 p’ >>
 metis_tac [generate_certificate,close_recursion]
QED
val _=export_theory();

