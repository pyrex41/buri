open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory;
open HeapTheory RetimingTheory;
val _ = new_theory "FlexRows";
(* Only named edges may cite N. Lambda bodies must have a finite
   structural derivation under their actual captured slots. *)
Inductive flex:
[~value:]
  leaf l a = SOME v ∧ leaf r b = SOME v ⇒ flex p q N l a r b
[~pair:]
  flex p q N l a r b ∧ flex p q N l c r d ⇒
  flex p q N l (More a c) r (More b d)
[~prim:]
  flex p q N l a r b ⇒ flex p q N l (Prim k a) r (Prim k b)
[~seq:]
  flex p q N l a r b ∧ flex p q N l c r d ⇒
  flex p q N l (SeqK a c) r (SeqK b d)
[~branch:]
  flex p q N l g r h ∧ flex p q N l a r b ∧ flex p q N l c r d ⇒
  flex p q N l (IfK g a c) r (IfK h b d)
[~localK:]
  flex p q N l a r b ∧ (∀v. flex p q N ((i,v)::l) c ((j,v)::r) d) ⇒
  flex p q N l (Local i a c) r (Local j b d)
[~lambda:]
  ((captures (SOME binder) a l = []) ⇔ (captures (SOME binder) b r = [])) ∧
  (∀x. flex p q N ((binder,x)::captures (SOME binder) a l) a
                   ((binder,x)::captures (SOME binder) b r) b) ⇒
  flex p q N l (Lam site (SOME binder) a) r (Lam site (SOME binder) b)
[~thunk:]
  ((captures NONE a l = []) ⇔ (captures NONE b r = [])) ∧
  flex p q N (captures NONE a l) a (captures NONE b r) b ⇒
  flex p q N l (Lam site NONE a) r (Lam site NONE b)
[~invoke:]
  flex p q N l a r b ∧ flex p q N l c r d ⇒
  flex p q N l (Invoke a c) r (Invoke b d)
[~call:]
  ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
  LENGTH xs = LENGTH ys ∧ flex p q N l args r rest ∧
  (∀vs. LENGTH vs = LENGTH xs ⇒ N (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
  flex p q N l (Named i args) r (Named j rest)
[~fix:]
  ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
  leaf l x = SOME s ∧ N [(u,s)] a [] b ⇒
  flex p q N l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
[~yes:]
  leaf l g = SOME (Sym 1) ∧ flex p q N l a r d ⇒
  flex p q N l (IfK g a b) r d
[~no:]
  leaf l g = SOME (Sym 0) ∧ flex p q N l b r d ⇒
  flex p q N l (IfK g a b) r d
End


Definition complete_def:
 complete p q N ⇔ ∀l a r b. N l a r b ⇒ flex p q N l a r b
End
Theorem flex_step:
 complete p q N ∧ reentry (flex p q N) p q n ∧
 (∀l a r b. flex p q N l a r b ⇒ timed (flex p q N) p q n l a r b) ⇒
 ∀l a r b. flex p q N l a r b ⇒ timed (flex p q N) p q (SUC n) l a r b
Proof
 strip_tac >> ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’] flex_strongind) >>
 rpt conj_tac >> rpt strip_tac >> fs [complete_def]
 >- (rw [timed_def] >> irule tracks_step >> BETA_TAC >>
     imp_res_tac leaf_eval >> simp [] >> irule tracks_const >> simp [agrees_def])
 >- metis_tac [timed_pair]
 >- metis_tac [timed_prim]
 >- metis_tac [timed_seq]
 >- metis_tac [timed_branch]
 >- metis_tac [timed_local]
 >- (rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
     irule tracks_const >> irule allocate_sim >> simp [allocOK_def,opens_def])
 >- (rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
     irule tracks_const >> irule allocate_sim >> simp [allocOK_def,opens_def])
 >- metis_tac [timed_invoke]
 >- (irule timed_call >> metis_tac [])
 >- (irule timed_fixed >> metis_tac [])
 >- (irule (SIMP_RULE std_ss [] (Q.INST [‘test’|->‘T’] timed_select)) >> metis_tac [])
 >> irule (SIMP_RULE std_ss [] (Q.INST [‘test’|->‘F’] timed_select)) >> metis_tac []
QED
Theorem retimed_induction:
 complete p q N ⇒
 ∀n. (∀l a r b. flex p q N l a r b ⇒ timed (flex p q N) p q n l a r b) ∧
     reentry (flex p q N) p q n
Proof
 strip_tac >> Induct >- simp [idle,reentry_def] >>
 metis_tac [timed_enter,flex_step]
QED
val _=export_theory();
