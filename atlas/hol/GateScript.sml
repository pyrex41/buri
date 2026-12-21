open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory DepthTheory
 CoreReadTheory UniversalTheory FrontTheory DriveTheory PublishTheory;
val _=new_theory "Gate";
(* Admission rules, with separate proof obligations for unrestricted search.
   A failed or unavailable certificate needs no hypothesis on the search. *)
Inductive publish:
[~baseline:] publish p i s (specialize p i s)
[~graph:]
  (∀n. normal n p i 2 (run a n u)) ∧
  (∀n. normal n q j 1 (run b n v)) ∧ accepts a b u v s R ⇒
  publish p i s (Linked q j)
[~finite:]
  (∀x w. FST (goK p i [s;x] m w) ≠ Timeout ∧
         goK q j [x] k w = goK p i [s;x] m w) ⇒
  publish p i s (Linked q j)
End
Definition finishes_def:
 finishes c x w obs ⇔ ∃n. FST (execute c x n w) ≠ Timeout ∧
   observeK (execute c x n w) = obs
End
Theorem finish_link:
 finishes (Linked q j) x w obs ⇔ completes q j [x] w obs
Proof simp [finishes_def,execute_def,completes_def] >> metis_tac []
QED
Theorem publish_sound:
 ∀p i s c. publish p i s c ⇒
  ∀x w obs. finishes c x w obs ⇔ completes p i [s;x] w obs
Proof
 rw [Once publish_cases] >> simp [finish_link]
 >- (simp [finishes_def,specialize_sound,completes_def] >> metis_tac [])
 >- (drule_all clock_sound >> simp []) >>
 first_x_assum (qspecl_then [‘x’,‘w’] strip_assume_tac) >>
 simp [finish_link] >> metis_tac [deterministic]
QED
Theorem total_optimizing_release:
 ∀p i s. (∃c. publish p i s c) ∧
  ∀c x w obs. publish p i s c ⇒
    (finishes c x w obs ⇔ completes p i [s;x] w obs)
Proof metis_tac [publish_baseline,publish_sound]
QED
Theorem frontend_release:
 sourceD ds = SOME d ⇒
 publish (table d) 2 s (install (residual d s)) ∧
 ∀c x w obs. publish (table d) 2 s c ⇒
  (finishes c x w obs ⇔
    completes (labels 0 (pinned (rows (λvs b. expand b) ds))) 2 [s;x] w obs)
Proof
 strip_tac >> conj_tac >- simp [load_opt,publish_baseline] >>
 drule frontend >> simp [] >> metis_tac [publish_sound]
QED
val _=export_theory();


