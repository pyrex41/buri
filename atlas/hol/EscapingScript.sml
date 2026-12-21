open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open EquivarianceTheory RetimingTheory FlexRowsTheory DialogTheory;
val _=new_theory "Escaping";
Definition logR_def:
 logR f (xs:history) = MAP (λ(events,s). (MAP (rd f) events,rs f s)) xs
End
Definition respects_def:
 respects f (a:request) (b:request) ⇔ ∀xs.
 b (logR f xs) = (rd f (FST (a xs)),rd f (SND (a xs)))
End
Theorem logR_cons:
 logR f (observeK x::xs) = observeK (rr f x)::logR f xs
Proof Cases_on ‘x’ >> simp [logR_def,observeK_def,rr_def,rwld_def]
QED
Theorem rr_timeout[simp]:
 FST (rr f x) = Timeout ⇔ FST x = Timeout
Proof Cases_on ‘x’ >> Cases_on ‘q’ >> simp [rr_def,rs_def]
QED
Theorem rr_state:
 SND (rr f x) = rwld f (SND x)
Proof Cases_on ‘x’ >> simp [rr_def]
QED
Theorem dialogue_re:
 faithful f ⇒ ∀ks js. LIST_REL (respects f) ks js ⇒ ∀w log out.
 (dialogue (rprog f p) (rwld f w) (logR f log) js out ⇔
  ∃xs. dialogue p w log ks xs ∧ out = logR f xs)
Proof
 strip_tac >> Induct >> Cases_on ‘js’ >> simp [dialogue_def] >>
 rpt strip_tac >> fs [respects_def] >>
 simp [enter_re,rr_state,GSYM logR_cons] >> metis_tac []
QED
Theorem replay_re:
 faithful f ∧ LIST_REL (respects f) ks js ⇒
 (replay (rprog f p) (λn. rr f (X n)) js out ⇔ ∃xs. replay p X ks xs ∧ out = logR f xs)
Proof
 strip_tac >> drule_all dialogue_re >> strip_tac >>
 simp [replay_def,rr_state] >>
 ‘∀x. [observeK (rr f x)] = logR f [observeK x]’ by simp [logR_cons,SIMP_RULE std_ss [MAP] (Q.INST [‘xs’|->‘[]’] logR_def)] >>
 simp [] >> metis_tac []
QED
Theorem escaping_sound:
 faithful f ∧ complete p q N ∧ flex p q N l a r b ∧ worlds (flex p q N) w t ∧
 LIST_REL (respects f) ks js ⇒
 (replay (rprog f q) (λn. evalK (rprog f q) n (renv f r) (re f b) (rwld f t)) js out ⇔
  ∃xs. replay p (λn. evalK p n l a w) ks xs ∧ out = logR f xs)
Proof
 strip_tac >> simp [eval_re] >>
 drule_all retimed_clients >> strip_tac >> simp [] >> ho_match_mp_tac (GEN_ALL replay_re) >> simp []
QED
val _=export_theory();

