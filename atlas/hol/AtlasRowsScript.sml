open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory ClockTheory InlineTheory;
val _ = new_theory "AtlasRows";
Theorem accepted_rows:
 accepts a b u v s R ⇒ ∀n. R (run a n) (run b n)
Proof simp [accepts_def] >> strip_tac >> Induct >> metis_tac [run_def]
QED
Theorem row_sound:
 (∀n. normal n p i ar (run a n u)) ∧ (∀n. normal n q j br (run b n v)) ∧
 LENGTH xs = ar ∧ LENGTH ys = br ∧
 (∀n. run b n v ys unused = run a n u xs unused) ⇒
 ∀w obs. completes p i xs w obs ⇔ completes q j ys w obs
Proof
 strip_tac >> rpt gen_tac >>
 ‘∀n. bounds F n w (run a n u xs unused) (λm. goK p i xs m w)’ by
    (gen_tac >> fs [normal_def] >> qpat_x_assum ‘∀n xs w. bounds _ _ _ _ (λm. goK p _ _ _ _)’
      (qspecl_then [‘n’,‘xs’,‘w’] mp_tac) >> simp []) >>
 ‘∀n. bounds F n w (run b n v ys unused) (λm. goK q j ys m w)’ by
    (gen_tac >> fs [normal_def] >> qpat_x_assum ‘∀n xs w. bounds _ _ _ _ (λm. goK q _ _ _ _)’
      (qspecl_then [‘n’,‘ys’,‘w’] mp_tac) >> simp []) >>
 qpat_x_assum ‘∀n. bounds _ _ _ _ (λm. goK p _ _ _ _)’ (mp_tac o HO_MATCH_MP (GEN_ALL limits)) >>
 qpat_x_assum ‘∀n. bounds _ _ _ _ (λm. goK q _ _ _ _)’ (mp_tac o HO_MATCH_MP (GEN_ALL limits)) >> simp []
QED
Definition loaded_def:
 loaded p w id k ⇔ ∃v b cap. ALOOKUP w.heap id = SOME (SOME v,b,cap) ∧
    ∀n y. models F n p ((v,y)::cap) b (k n y)
End
Theorem ready_limit:
 (∀n. ready n p i (run a n u)) ∧ loaded p w id k ⇒
 (completes p i [x;Proc id] w obs ⇔ ∃n. SND (run a n u [x] (k n)) ≠ Timeout ∧
    obs = (w.events ++ FST (run a n u [x] (k n)),SND (run a n u [x] (k n))))
Proof
 rw [loaded_def] >>
 ‘∀n. bounds F n w (run a n u [x] (k n)) (λm. goK p i [x;Proc id] m w)’ by
   (gen_tac >> fs [ready_def] >> first_x_assum (qspecl_then
     [‘n’,‘x’,‘id’,‘v’,‘b’,‘cap’,‘k n’,‘w’] mp_tac) >> simp []) >>
 first_x_assum (mp_tac o HO_MATCH_MP (GEN_ALL limits)) >> simp []
QED
Theorem ready_sound:
 (∀n. ready n p i (run a n u)) ∧ (∀n. ready n q j (run b n v)) ∧
 (∀n k. run b n v [y] k = run a n u [x] k) ⇒
 ∀w t id jd k obs. loaded p w id k ∧ loaded q t jd k ∧ w.events = t.events ⇒
 (completes p i [x;Proc id] w obs ⇔ completes q j [y;Proc jd] t obs)
Proof
 rpt strip_tac >> drule_all ready_limit >> strip_tac >>
 qpat_x_assum ‘∀n. ready n q _ _’ kall_tac >>
 drule_all ready_limit >> simp []
QED


(* Body substitution is valid at the call boundary even if no matching
   residual call exists. Only the callee's own environment is installed. *)
Theorem inline_unary:
 ALOOKUP p i = SOME ([v],b) ∧ models F (SUC n) p env e a ∧
 (∀x. models F (SUC n) p [(v,x)] b (k x)) ⇒
 models F (SUC n) p env (Named i (More e (Lit Nil))) (bind a k)
Proof
 strip_tac >>
 ‘normal n p i 1 (λxs cb. k (HD xs))’ by
  (irule normal_body >> qexistsl_tac [‘b’,‘[v]’] >> simp [] >>
   Cases >> simp [] >> rw [] >> irule weaken >> simp []) >>
 ‘models F (SUC n) p env (More e (Lit Nil))
    (bind a (λx. bind (ret Nil) (λy. ret (Cell x y))))’ by
  (irule more >> simp [leaf]) >>
 drule_all named >> simp [bind_assoc,bind_ret,argsK_def,ETA_AX]
QED
Theorem inline_local:
 models F (SUC n) p [] e a ∧ (∀x. models F (SUC n) p [(v,x)] b (k x)) ⇒
 models F (SUC n) p [] (Local v e b) (bind a k)
Proof
 rw [models_def] >> irule delay >> simp [evalK_def] >>
 ho_match_mp_tac chain2 >> rw [] >> irule lower >> simp []
QED
Definition finishes_def:
 finishes p env e w obs ⇔ ∃m. FST (evalK p m env e w) ≠ Timeout ∧
   obs = observeK (evalK p m env e w)
End
Theorem finished_bounds:
 (∀n. models F (SUC n) p env e (a n)) ⇒
 (finishes p env e w obs ⇔ ∃n. SND (a n) ≠ Timeout ∧ obs = (w.events ++ FST(a n),SND(a n)))
Proof
 simp [models_def,bounds_def,finishes_def,same_def] >> strip_tac >> eq_tac >> strip_tac
 >- (qexists_tac ‘m’ >> first_x_assum (qspecl_then [‘m’,‘w’] strip_assume_tac) >>
     first_x_assum (qspec_then ‘m’ mp_tac) >> Cases_on ‘evalK p m env e w’ >> fs [observeK_def] >> metis_tac [])
 >> first_x_assum (qspecl_then [‘n’,‘w’] strip_assume_tac) >> res_tac >> qexists_tac ‘b’ >>
 Cases_on ‘r’ >> fs [observeK_def]
QED
Theorem inline_sound:
 ALOOKUP p i = SOME ([v],b) ∧
 (∀n. models F (SUC n) p [] e (a n)) ∧
 (∀n x. models F (SUC n) p [(v,x)] b (k n x)) ⇒
 ∀w obs. finishes p [] (Named i (More e (Lit Nil))) w obs ⇔
         finishes p [] (Local v e b) w obs
Proof
 strip_tac >>
 ‘∀n. models F (SUC n) p [] (Named i (More e (Lit Nil))) (bind (a n) (k n))’
    by (gen_tac >> irule inline_unary >> simp [] >> qexistsl_tac [‘b’,‘v’] >> simp []) >>
 ‘∀n. models F (SUC n) p [] (Local v e b) (bind (a n) (k n))’
    by (gen_tac >> irule inline_local >> simp []) >>
 pop_assum (mp_tac o HO_MATCH_MP (GEN_ALL finished_bounds)) >>
 pop_assum (mp_tac o HO_MATCH_MP (GEN_ALL finished_bounds)) >> simp []
QED
val _=export_theory();


