open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory FlexRowsTheory;
val _=new_theory "Dialog";

(* A client can use every previous result and event, including old aliases.
   Resource bounds are existential for each completed invocation. *)
Type request = “:history -> datum # datum”
Definition dialogue_def:
 (dialogue p w log ([]:request list) out ⇔ out = log) ∧
 (dialogue p w log (ask::ks) out ⇔
  ∃n. let cmd = ask log;
          x = evalK p n [] (Enter (FST cmd) (SND cmd)) w in
      FST x ≠ Timeout ∧ dialogue p (SND x) (observeK x::log) ks out)
End
Definition replay_def:
 replay p X ks out ⇔ ∃n. FST (X n) ≠ Timeout ∧
   dialogue p (SND (X n)) [observeK (X n)] ks out
End
Theorem finite_witness:
 (∀n. tracks C n X Y) ⇒
 (∀n. FST (X n) ≠ Timeout ⇒ ∃m. agrees C (X n) (Y m)) ∧
 (∀n. FST (Y n) ≠ Timeout ⇒ ∃m. agrees C (X m) (Y n))
Proof simp [tracks_def,follows_def] >> metis_tac [arithmeticTheory.LE_REFL]
QED
Theorem status_agrees:
 agrees C x y ⇒ FST x = FST y
Proof Cases_on ‘x’ >> Cases_on ‘y’ >> simp [agrees_def]
QED
Theorem replay_step:
 (∀n. tracks C n X Y) ∧
 (∀w t log. worlds C w t ⇒ (dialogue p w log ks out ⇔ dialogue q t log ks out)) ⇒
 ((∃n. FST (X n) ≠ Timeout ∧ dialogue p (SND (X n)) (observeK (X n)::log) ks out) ⇔
  (∃m. FST (Y m) ≠ Timeout ∧ dialogue q (SND (Y m)) (observeK (Y m)::log) ks out))
Proof
 strip_tac >> drule finite_witness >> strip_tac >> eq_tac >> strip_tac >>
 res_tac >> imp_res_tac agrees_observe >> imp_res_tac status_agrees >>
 imp_res_tac final_world
 >- (qexists_tac ‘m’ >> gvs [] >> metis_tac [])
 >> qexists_tac ‘m'’ >> gvs [] >> metis_tac []
QED
Theorem dialogue_sound:
 (∀n. reentry C p q n) ⇒
 ∀ks w t log. worlds C w t ⇒ (dialogue p w log ks out ⇔ dialogue q t log ks out)
Proof
 strip_tac >> Induct >> simp [dialogue_def] >> rpt strip_tac >>
 ho_match_mp_tac (GEN_ALL replay_step) >> qexists_tac ‘C’ >>
 metis_tac [timed_def,reentry_def]
QED
Theorem retimed_clients:
 complete p q N ∧ flex p q N l a r b ∧ worlds (flex p q N) w t ⇒
 ∀ks out. replay p (λk. evalK p k l a w) ks out ⇔ replay q (λk. evalK q k r b t) ks out
Proof
 strip_tac >> drule retimed_induction >> strip_tac >>
 simp [replay_def] >> rpt gen_tac >>
 ho_match_mp_tac (GEN_ALL replay_step) >> qexists_tac ‘flex p q N’ >>
 metis_tac [timed_def,dialogue_sound]
QED
val _=export_theory();

