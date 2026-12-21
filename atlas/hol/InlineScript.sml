open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory ClockTheory;
val _ = new_theory "Inline";
Theorem singleton_next:
 nextK (evalK p (SUC m) env (More e (Lit Nil)) w) k =
 nextK (evalK p m env e w) (λx h. k (Cell x Nil) h)
Proof
 simp [Once evalK_def] >> Cases_on ‘evalK p m env e w’ >> Cases_on ‘q’ >>
 simp [nextK_def] >> Cases_on ‘m’ >> fs [evalK_def,nextK_def]
QED
Theorem immediate_eq:
 FILTER (λp. MEM (FST p) (used (Lam i (SOME v) b))) env = cap ∧ cap ≠ [] ⇒
 evalK p (SUC (SUC m)) env (Invoke (Lam i (SOME v) b) (More e (Lit Nil))) w =
 nextK (evalK p m env e (alloc i v b cap w))
   (λx h. evalK p (SUC m) env (Enter (Proc (2*w.supply+1)) (Cell x Nil)) h)
Proof
 strip_tac >> simp [Once evalK_def] >>
 ‘evalK p (SUC m) env (Lam i (SOME v) b) w =
 (OK (Proc (2*w.supply+1)),alloc i v b cap w)’ by simp [evalK_def,closeK_def,alloc_def] >>
 simp [nextK_def,singleton_next]
QED
Theorem immediate:
 FILTER (λp. MEM (FST p) (used (Lam i (SOME v) b))) env = cap ∧ cap ≠ [] ∧
 models F (SUC n) p env e a ∧ (∀x. models F (SUC n) p ((v,x)::cap) b (k x)) ⇒
 models F (SUC n) p env (Invoke (Lam i (SOME v) b) (More e (Lit Nil))) (bind a k)
Proof
 simp [models_def] >> strip_tac >> gen_tac >> irule delay >> conj_tac >- simp [evalK_def] >>
 irule wait_one >> conj_tac >- simp [evalK_def,nextK_def] >>
 drule_all immediate_eq >> strip_tac >> simp [] >> irule transport >> qexists_tac ‘alloc i v b cap w’ >>
 simp [fresh_frame] >> ho_match_mp_tac chain >> conj_tac >- (irule lower >> simp []) >>
 rw [] >> drule_all retained >> strip_tac >> simp [evalK_def] >> irule lower >> simp []
QED

Definition ready_def:
 ready n p i (f:datum list -> callback -> answer) ⇔
 ∀x id v b cap k w.
   ALOOKUP w.heap id = SOME (SOME v,b,cap) ∧
   (∀y. models F n p ((v,y)::cap) b (k y)) ⇒
   bounds F n w (f [x] k) (λm. goK p i [x;Proc id] m w)
End
Theorem ready_zero:
 ALOOKUP p i = SOME ([u;z],body) ⇒ ready 0 p i (λxs k. ([],Timeout))
Proof simp [ready_def,goK_def,bounds_def,evalK_def]
QED
Theorem notify:
 ALOOKUP env z = SOME (Proc id) ∧ ALOOKUP env u = SOME x ∧
 ALOOKUP w.heap id = SOME (SOME v,b,cap) ∧ models F n p ((v,x)::cap) b a ⇒
 bounds F n w a (λm. evalK p m env (Invoke (Var z) (More (Var u) (Lit Nil))) w)
Proof
 rw [models_def] >> irule wait_one >> conj_tac >- simp [evalK_def] >>
 irule wait_one >> conj_tac >- simp [evalK_def,nextK_def] >>
 ‘∀m. evalK p (SUC (SUC m)) env (Invoke (Var z) (More (Var u) (Lit Nil))) w =
       evalK p m ((v,x)::cap) b w’ by (simp [Once evalK_def] >> simp [singleton_next] >> simp [Once evalK_def,nextK_def] >> Cases >> simp [evalK_def,nextK_def]) >> simp []
QED
Theorem strict2:
 bounds T n w a f ∧ (∀x h. frame T w h ⇒ bounds F n h (k x) (λm. g m x h)) ⇒
 bounds F n w (bind a k) (λm. nextK (f m) (g m))
Proof strip_tac >> ‘∀m. g m = (λx h. g m x h)’ by simp [FUN_EQ_THM] >> once_rewrite_tac [ASSUME “∀m:num. (g:num -> datum -> world -> status # world) m = (λx h. g m x h)”] >> ho_match_mp_tac strict_chain >> simp []
QED
Theorem ready_body:
 ALOOKUP p i = SOME ([u;z],SeqK pre (SeqK (Invoke (Var z) (More (Var u) (Lit Nil))) (Var u))) ∧
 u ≠ z ∧
 (∀x id. models T (SUC n) p [(u,x);(z,Proc id)] pre (a x)) ∧
 (∀x k. f [x] k = bind (a x) (λ_. bind (k x) (λ_. ret x))) ⇒
 ready (SUC n) p i f
Proof
 rw [ready_def,goK_def] >> irule delay >> simp [evalK_def] >>
 ho_match_mp_tac strict2 >> conj_tac >- (irule lower >> fs [models_def]) >>
 rpt strip_tac >> irule wait_one >> simp [evalK_def] >>
 ho_match_mp_tac chain2 >> conj_tac
 >- (irule notify >> qexistsl_tac [‘b’,‘cap’,‘id’,‘v’,‘x’] >> fs [ALOOKUP_def,frame_def] >> irule weaken >> simp [])
 >> rw [] >> irule wait_one >> simp [evalK_def,ALOOKUP_def,returned]
QED



Definition addr_def:
 addr i cap w = if (cap:envK) = [] then 2*i else 2*w.supply+1
End
Theorem push_eq:
 FILTER (λp. MEM (FST p) (used (Lam i (SOME v) b))) env = cap ⇒
 evalK p (SUC m) env (Named j (More e (More (Lam i (SOME v) b) (Lit Nil)))) w =
 nextK (evalK p (PRE m) env e w)
 (λx h. if m < 3 then (Timeout,h) else
    goK p j [x;Proc (addr i cap h)] m (alloc i v b cap h))
Proof
 strip_tac >> simp [Once evalK_def] >> Cases_on ‘m’ >- simp [evalK_def,nextK_def] >>
 simp [Once evalK_def] >> simp [] >>
 Cases_on ‘evalK p n env e w’ >> Cases_on ‘q’ >> simp [nextK_def] >>
 Cases_on ‘n’ >- simp [Once evalK_def,nextK_def] >>
 Cases_on ‘n'’ >> simp [Once evalK_def] >> simp [Once evalK_def,nextK_def] >> simp [Once evalK_def,nextK_def,closeK_def,goK_def,alloc_def,addr_def,argsK_def]
QED
Theorem pre_bound:
 bounds s n w a f ⇒ bounds s n w a (λm. f (PRE m))
Proof
 rw [bounds_def] >>
 res_tac >> qexistsl_tac [‘SUC b’,‘r’] >> simp [] >> Cases >> simp []
QED
Theorem masked:
 bounds s n w a f ⇒ bounds s n w a (λm. if m < 3 then (Timeout,h) else f m)
Proof
 rw [bounds_def] >> TRY (IF_CASES_TAC >> simp [] >> NO_TAC) >>
 res_tac >> qexistsl_tac [‘b+3’,‘r’] >> simp [] >> rw [] >> ‘¬(m < 3) ∧ b ≤ m’ by decide_tac >> simp []
QED
Theorem push:
 FILTER (λp. MEM (FST p) (used (Lam i (SOME v) b))) env = cap ∧
 models F (SUC n) p env e a ∧ (∀x. models F (SUC n) p ((v,x)::cap) b (k x)) ∧ ready n p j f ⇒
 models F (SUC n) p env (Named j (More e (More (Lam i (SOME v) b) (Lit Nil))))
   (bind a (λx. f [x] k))
Proof
 strip_tac >> simp [models_def] >> gen_tac >> irule delay >> conj_tac >- simp [evalK_def] >>
 drule push_eq >> strip_tac >> simp [] >> ho_match_mp_tac chain >>
 conj_tac >- (irule (BETA_RULE (Q.INST [‘f’ |-> ‘λm. evalK p m env e w’] pre_bound)) >> irule lower >> fs [models_def]) >>
 rpt strip_tac >> ho_match_mp_tac masked >> irule transport >> qexists_tac ‘alloc i v b cap h’ >>
 simp [fresh_frame] >> fs [ready_def] >>
 first_x_assum (qspecl_then [‘x’,‘addr i cap h’,‘v’,‘b’,‘cap’,‘k’,‘alloc i v b cap h’] mp_tac) >>
 simp [alloc_def,addr_def,ALOOKUP_def] >> disch_then irule >> rw [] >> irule weaken >> simp []
QED






Definition completes_def:
 completes p i xs w obs ⇔ ∃m. FST (goK p i xs m w) ≠ Timeout ∧
  obs = observeK (goK p i xs m w)
End
Theorem limits:
 (∀n. bounds F n w (a n) (λm. goK p i xs m w)) ⇒
 (completes p i xs w obs ⇔ ∃n. SND (a n) ≠ Timeout ∧ obs = (w.events ++ FST (a n), SND (a n)))
Proof
 simp [bounds_def,completes_def,same_def] >> strip_tac >> eq_tac >> strip_tac
 >- (qexists_tac ‘m’ >> first_x_assum (qspec_then ‘m’ strip_assume_tac) >>
     first_x_assum (qspec_then ‘m’ mp_tac) >> Cases_on ‘goK p i xs m w’ >> fs [observeK_def] >> metis_tac [])
 >> first_x_assum (qspec_then ‘n’ strip_assume_tac) >> res_tac >> qexists_tac ‘b’ >>
 Cases_on ‘r’ >> fs [observeK_def]
QED
Theorem clock_sound:
 (∀n. normal n p i 2 (run a n u)) ∧ (∀n. normal n q j 1 (run b n v)) ∧
 accepts a b u v s R ⇒
 ∀d w obs. completes p i [s;d] w obs ⇔ completes q j [d] w obs
Proof
 strip_tac >> rpt gen_tac >>
 ‘∀n. bounds F n w (run a n u [s;d] unused) (λm. goK p i [s;d] m w)’ by
   (gen_tac >> fs [normal_def] >> qpat_x_assum ‘∀n xs w. bounds _ _ _ _ (λm. goK p _ _ _ _)’ (qspecl_then [‘n’,‘[s;d]’,‘w’] mp_tac) >> simp []) >>
 ‘∀n. bounds F n w (run b n v [d] unused) (λm. goK q j [d] m w)’ by
   (gen_tac >> fs [normal_def] >> first_x_assum (qspecl_then [‘n’,‘[d]’,‘w’] mp_tac) >> simp []) >>
 drule_all specialization_sound >> strip_tac >>
 qpat_x_assum ‘∀n. bounds _ _ _ _ (λm. goK p _ _ _ _)’ (mp_tac o HO_MATCH_MP (GEN_ALL limits)) >>
 qpat_x_assum ‘∀n. bounds _ _ _ _ (λm. goK q _ _ _ _)’ (mp_tac o HO_MATCH_MP (GEN_ALL limits)) >>
 simp []
QED
Theorem index_start:
 p = xs ⇒ ∀k:num. 0 ≤ k ⇒ ALOOKUP (p:functions) k = ALOOKUP xs k
Proof simp []
QED
Theorem index_step:
 (∀k:num. j ≤ k ⇒ ALOOKUP (p:functions) k = ALOOKUP ((j,v)::xs) k) ⇒
 ALOOKUP p j = SOME v ∧ (∀k. SUC j ≤ k ⇒ ALOOKUP p k = ALOOKUP xs k)
Proof simp [ALOOKUP_def] >> rw [] >> first_x_assum (qspec_then ‘k’ mp_tac) >>
 ‘j ≤ k ∧ j ≠ k’ by decide_tac >> simp []
QED
val _ = export_theory();

