open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory;
val _=new_theory "WorldLogic";
Type savedK = “:num option # expr # envK”
Type worldsK = “:links -> world -> world -> bool”
Definition statusR_def:
 (statusR R (OK x) (OK y) ⇔ related R x y) ∧
 (statusR R (Fault x) (Fault y) ⇔ related R x y) ∧
 (statusR R _ _ ⇔ F)
End
Definition finishR_def:
 finishR (wrel:worldsK) R a b ⇔ ∃S. grows R S ∧ wrel S (SND a) (SND b) ∧ statusR S (FST a) (FST b)
End
Definition computation_def:
 computation wrel R (X:num -> status # world) (Y:num -> status # world) ⇔
 (∀n. FST (X n) ≠ Timeout ⇒ ∃m. finishR wrel R (X n) (Y m)) ∧
 (∀m. FST (Y m) ≠ Timeout ⇒ ∃n. finishR wrel R (X n) (Y m))
End
Definition resumeK_def:
 (resumeK p (SOME v,b,l) x w n = evalK p n ((v,x)::l) b w) ∧
 (resumeK p (NONE,b,l) x w n = evalK p n l b w)
End
Definition future_def:
 future p q wrel R (a:savedK) (b:savedK) ⇔
 (FST a = NONE ⇔ FST b = NONE) ∧
 ∀S w t x y. grows R S ∧ wrel S w t ∧ related S x y ⇒
 computation wrel S (resumeK p a x w) (resumeK q b y t)
End
Definition kr_def:
 (kr p q 0 R w t ⇔ paired (λS a b. T) R w t) ∧
 (kr p q (SUC n) R w t ⇔ kr p q n R w t ∧
    paired (future p q (kr p q n)) R w t)
End
Theorem future_monotone:
 persistent (future p q wrel)
Proof simp [persistent_def,future_def,grows_def] >> metis_tac []
QED
Theorem kr_base:
 ∀n. kr p q n R w t ⇒ paired (λS a b. T) R w t
Proof Induct >> simp [kr_def] >> metis_tac []
QED
Theorem kr_weaken:
 ∀n m. kr p q n R w t ∧ m ≤ n ⇒ kr p q m R w t
Proof
 Induct >> simp [] >> rpt strip_tac >> Cases_on ‘m = SUC n’ >> gvs [kr_def] >>
 first_x_assum irule >> simp []
QED
Theorem kr_empty:
 ∀n. kr p q n (λi j. F) initial initial
Proof Induct >> simp [kr_def,empty_world]
QED
Theorem kr_equality:
 kr p q n R w t ∧ related R a b ∧ related R c d ⇒
 FST (stepK EqK [a;c] w) = FST (stepK EqK [b;d] t)
Proof metis_tac [kr_base,paired_def,equality_instruction]
QED
Theorem kr_install:
 ∀n. kr p q n R w t ∧ compatible R i j ∧
 (∀m. m < n ⇒ future p q (kr p q m) (join R i j) a b) ⇒
 kr p q n (join R i j)
   (w with <|supply := u; heap := (i,a)::w.heap|>)
   (t with <|supply := v; heap := (j,b)::t.heap|>)
Proof
 Induct >> simp [kr_def] >> rpt strip_tac
 >- (irule install >> simp [persistent_def])
 >> irule install >> simp [future_monotone]
QED

Theorem kr_reentry:
 kr p q (SUC n) R w t ∧ related R (Proc i) (Proc j) ⇒
 ∃a b. ALOOKUP w.heap i = SOME a ∧ ALOOKUP t.heap j = SOME b ∧
  future p q (kr p q n) R a b
Proof simp [kr_def] >> metis_tac [WorldBijectionTheory.reentry]
QED
Theorem status_complete:
 statusR R s t ⇒ s ≠ Timeout ∧ t ≠ Timeout
Proof Cases_on ‘s’ >> Cases_on ‘t’ >> simp [statusR_def]
QED
Theorem completion_iff:
 computation wrel R x y ⇒
 ((∃n. FST (x n) ≠ Timeout) ⇔ ∃m. FST (y m) ≠ Timeout)
Proof simp [computation_def,finishR_def] >> metis_tac [status_complete]
QED
Theorem kr_alias:
 kr p q n R w t ∧ related R a b ∧ related R c d ⇒ (a = c ⇔ b = d)
Proof metis_tac [kr_base,paired_def,preserves_alias]
QED
Theorem kr_shift:
 computation wrel R x y ∧ FST (u 0) = Timeout ∧ FST (v 0) = Timeout ∧
 (∀n. u (SUC n) = x n) ∧ (∀n. v (SUC n) = y n) ⇒ computation wrel R u v
Proof
 simp [computation_def] >> strip_tac >> conj_tac >> Cases >> simp [] >>
 strip_tac >> res_tac >> metis_tac []
QED
Theorem client_apply:
 kr p q (SUC n) R w t ∧ related R (Proc i) (Proc j) ∧
 ALOOKUP w.heap i = SOME (SOME u,a,l) ∧ ALOOKUP t.heap j = SOME (SOME v,b,r) ∧
 related R x y ⇒
 computation (kr p q n) R
   (λk. evalK p k [] (Enter (Proc i) (Cell x Nil)) w)
   (λk. evalK q k [] (Enter (Proc j) (Cell y Nil)) t)
Proof
 strip_tac >> drule_all kr_reentry >> strip_tac >> gvs [future_def] >>
 irule kr_shift >> simp [CONJUNCT1 evalK_def,apply_capture] >> qexistsl_tac [‘resumeK p (SOME u,a,l) x w’,‘resumeK q (SOME v,b,r) y t’] >> fs [kr_def,resumeK_def] >>
 rpt conj_tac >> TRY (gen_tac >> irule apply_capture >> simp [] >> NO_TAC) >>
 first_x_assum irule >> simp [grows_def]
QED

Theorem client_force:
 kr p q (SUC n) R w t ∧ related R (Proc i) (Proc j) ∧
 ALOOKUP w.heap i = SOME (NONE,a,l) ∧ ALOOKUP t.heap j = SOME (NONE,b,r) ⇒
 computation (kr p q n) R
   (λk. evalK p k [] (Enter (Proc i) Nil) w)
   (λk. evalK q k [] (Enter (Proc j) Nil) t)
Proof
 strip_tac >> drule_all kr_reentry >> strip_tac >> gvs [future_def] >>
 irule kr_shift >> simp [CONJUNCT1 evalK_def] >>
 qexistsl_tac [‘resumeK p (NONE,a,l) Nil w’,‘resumeK q (NONE,b,r) Nil t’] >>
 fs [kr_def,resumeK_def] >> rpt conj_tac >>
 TRY (gen_tac >> irule force_capture >> simp [] >> NO_TAC) >>
 first_x_assum (qspecl_then [‘R’,‘w’,‘t’,‘Nil’,‘Nil’] mp_tac) >> simp [grows_def,related_nil]
QED
Theorem paired_hidden:
 paired C R w t ∧ ALOOKUP w.heap i = NONE ⇒
 paired C R (w with <|supply := u; heap := (i,a)::w.heap|>) t
Proof
 simp [paired_def,ALOOKUP_def] >> rpt strip_tac >>
 Cases_on ‘i'=i’ >> gvs [] >> metis_tac [optionTheory.NOT_NONE_SOME]
QED
Theorem hide_left:
 ∀n. kr p q n R w t ∧ ALOOKUP w.heap i = NONE ⇒
 kr p q n R (w with <|supply := u; heap := (i,a)::w.heap|>) t
Proof Induct >> simp [kr_def] >> metis_tac [paired_hidden]
QED
Theorem paired_hidden_right:
 paired C R w t ∧ ALOOKUP t.heap j = NONE ⇒
 paired C R w (t with <|supply := v; heap := (j,b)::t.heap|>)
Proof
 simp [paired_def,ALOOKUP_def] >> rpt strip_tac >>
 Cases_on ‘j'=j’ >> gvs [] >> metis_tac [optionTheory.NOT_NONE_SOME]
QED
Theorem hide_right:
 ∀n. kr p q n R w t ∧ ALOOKUP t.heap j = NONE ⇒
 kr p q n R w (t with <|supply := v; heap := (j,b)::t.heap|>)
Proof Induct >> simp [kr_def] >> metis_tac [paired_hidden_right]
QED
val _=export_theory();

