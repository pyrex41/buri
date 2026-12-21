open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory;
val _ = new_theory "Clock";
Definition frame_def:
 frame strict w h ⇔ h.globals = w.globals ∧ w.supply ≤ h.supply ∧
 (strict ⇒ h.heap = w.heap) ∧
 (∀k. k < w.supply ⇒ ALOOKUP h.heap (2*k+1) = ALOOKUP w.heap (2*k+1))
End
Theorem compose_frame:
 frame s w h ∧ frame s h t ⇒ frame s w t
Proof
 rw [frame_def] >> fs [] >> metis_tac [LESS_LESS_EQ_TRANS,LESS_EQ_TRANS,LESS_EQ_LESS_TRANS]
QED
Definition same_def:
 same s w a r ⇔ FST r = SND a ∧ (SND r).events = w.events ++ FST a ∧ frame s w (SND r)
End
Definition bounds_def:
 bounds s (n:num) w (a:answer) f ⇔
 (∀m. m ≤ n ⇒ FST (f m) = Timeout ∨ same s w a (f m)) ∧
 (SND a ≠ Timeout ⇒ ∃b r. same s w a r ∧ ∀m. b ≤ m ⇒ f m = r)
End
Definition models_def:
 models s n p env e a ⇔ ∀w. bounds s n w a (λm. evalK p m env e w)
End
Theorem chain:
 bounds s n w a f ∧
 (∀x h. frame s w h ⇒ bounds s n h (k x) (g x h)) ⇒
 bounds s n w (bind a k) (λm. nextK (f m) (λx h. g x h m))
Proof
 Cases_on ‘a’ >> Cases_on ‘r’ >> simp [bind_def,bounds_def,same_def] >>
 rpt strip_tac >> fs [] >>
 TRY (qpat_x_assum ‘m ≤ n’ assume_tac >> qpat_x_assum ‘∀i. i ≤ n ⇒ _’ (qspec_then ‘m’ mp_tac) >>
      Cases_on ‘f m’ >> simp [] >> rw [] >> simp [nextK_def])
 >- (qexistsl_tac [‘b’,‘r’] >> Cases_on ‘r’ >> fs [nextK_def])
 >- (first_x_assum (qspecl_then [‘d’,‘r'’] mp_tac) >> simp [] >> strip_tac >>
     first_x_assum (qspec_then ‘m’ mp_tac) >> simp [] >> rw [] >> simp [APPEND_ASSOC] >> disj2_tac >> irule compose_frame >> qexists_tac ‘r'’ >> simp [])
 >> Cases_on ‘r’ >> fs [] >> first_x_assum (qspecl_then [‘d’,‘r'’] mp_tac) >>
 simp [] >> strip_tac >> qexistsl_tac [‘b+b'’,‘r’] >> simp [APPEND_ASSOC] >>
 rw [] >> TRY (irule compose_frame >> qexists_tac ‘r'’ >> simp [] >> NO_TAC) >>
 ‘b ≤ m ∧ b' ≤ m’ by decide_tac >> simp [nextK_def]
QED


Theorem lower:
 bounds s (SUC n) w a f ⇒ bounds s n w a f
Proof simp [bounds_def] >> metis_tac [LESS_EQ_SUC_REFL,LESS_EQ_TRANS]
QED
Theorem delay:
 FST (f 0) = Timeout ∧ bounds s n w a (λm. f (SUC m)) ⇒ bounds s (SUC n) w a f
Proof
 rw [bounds_def] >- (Cases_on ‘m’ >> simp []) >>
 res_tac >> qexistsl_tac [‘SUC b’,‘r’] >> simp [] >> Cases >> simp []
QED
Theorem constant:
 same s w a r ⇒ bounds s n w a (λm. r)
Proof simp [bounds_def] >> metis_tac []
QED
Theorem lifted:
 bounds s n w a (λm. liftK a w)
Proof irule constant >> simp [liftK_def,same_def,frame_def]
QED
Theorem returned:
 bounds s n w (ret x) (λm. (OK x,w))
Proof irule constant >> simp [ret_def,same_def,frame_def]
QED
val start = rw [models_def] >> irule delay >> simp [evalK_def];
Theorem leaf:
 models s (SUC n) p env (Lit x) (ret x) ∧
 models s (SUC n) p env (Quoted x) (ret x)
Proof start >> irule returned
QED
Theorem variable:
 ALOOKUP env v = SOME x ⇒ models s (SUC n) p env (Var v) (ret x)
Proof start >> irule returned
QED
Theorem more:
 models s (SUC n) p env e a ∧ models s (SUC n) p env d b ⇒
 models s (SUC n) p env (More e d) (bind a (λx. bind b (λy. ret (Cell x y))))
Proof
 start >> ho_match_mp_tac chain >> simp [] >> conj_tac >- (irule lower >> simp []) >>
 rpt strip_tac >> ho_match_mp_tac chain >> simp [returned] >> irule lower >> simp []
QED
Theorem chain2:
 bounds s n w a f ∧ (∀x h. frame s w h ⇒ bounds s n h (k x) (λm. g m x h)) ⇒
 bounds s n w (bind a k) (λm. nextK (f m) (g m))
Proof strip_tac >> ‘∀m. g m = (λx h. g m x h)’ by simp [FUN_EQ_THM] >> once_rewrite_tac [ASSUME “∀m:num. (g:num -> datum -> world -> status # world) m = (λx h. g m x h)”] >> ho_match_mp_tac chain >> simp []
QED
Theorem sequence:
 models s (SUC n) p env e a ∧ models s (SUC n) p env d b ⇒
 models s (SUC n) p env (SeqK e d) (bind a (λx. b))
Proof start >> ho_match_mp_tac chain2 >> rw [] >> irule lower >> simp []
QED
Theorem cond:
 models s (SUC n) p env e a ∧ models s (SUC n) p env d b ∧ models s (SUC n) p env c z ⇒
 models s (SUC n) p env (IfK e d c) (bind a (λx. branch x b z))
Proof
 start >> ho_match_mp_tac chain >> rw [branch_def] >> TRY (irule lower >> simp [] >> NO_TAC) >>
 irule constant >> simp [bad_def,fail_def,same_def,frame_def]
QED




Definition primA_def:
 (primA HdK [x] = headD x) ∧ (primA TlK [x] = tailD x) ∧
 (primA PairK [x] = pairD x) ∧ (primA NumK [x] = numberD x) ∧
 (primA ConsK [x;y] = ret (Cell x y)) ∧ (primA EqK [x;y] = equalD x y) ∧
 (primA AddK [x;y] = addD x y) ∧ (primA SubK [x;y] = subD x y) ∧
 (primA MulK [x;y] = mulD x y) ∧ (primA LtK [x;y] = lessD x y) ∧
 (primA PerformK [x] = effect x) ∧ (primA RaiseK [x] = fail x) ∧
 (primA op xs = fail Nil)
End
Theorem primitive:
 models s (SUC n) p env e a ∧ op ≠ SetK ∧ op ≠ ValueK ⇒
 models s (SUC n) p env (Prim op e) (bind a (λx. primA op (argsK x)))
Proof
 start >> ho_match_mp_tac chain2 >> conj_tac >- (irule lower >> simp []) >>
 rw [] >> irule constant >> Cases_on ‘op’ >> fs [] >>
 Cases_on ‘argsK xs’ >> simp [same_def,frame_def,stepK_def,primA_def,bad_def,fail_def] >>
 Cases_on ‘t’ >> simp [stepK_def,primA_def,bad_def,fail_def,liftK_def,frame_def] >>
 Cases_on ‘t'’ >> simp [stepK_def,primA_def,bad_def,fail_def,liftK_def,frame_def,ret_def]
QED
Definition goK_def:
 goK p i xs m w = case ALOOKUP p i of NONE => bad w | SOME (ps,b) =>
 if LENGTH ps = LENGTH xs then evalK p m (ZIP (ps,xs)) b w else bad w
End
Definition normal_def:
 normal n p i ar (f:datum list -> callback -> answer) ⇔
 ∀xs w. bounds F n w (if LENGTH xs = ar then f xs unused else fail Nil) (λm. goK p i xs m w)
End
Theorem named:
 models F (SUC n) p env e a ∧ normal n p i ar f ⇒
 models F (SUC n) p env (Named i e)
   (bind a (λx. if LENGTH (argsK x) = ar then f (argsK x) unused else fail Nil))
Proof
 start >> ho_match_mp_tac chain >> conj_tac >- (irule lower >> simp []) >>
 fs [normal_def,goK_def]
QED
Theorem normal_body:
 ALOOKUP p i = SOME (ps,e) ∧ LENGTH ps = ar ∧
 (∀xs. LENGTH xs = ar ⇒ models F n p (ZIP (ps,xs)) e (f xs unused)) ⇒ normal n p i ar f
Proof
 rw [normal_def,goK_def] >> Cases_on ‘LENGTH xs = LENGTH ps’ >> fs [EQ_SYM_EQ] >> fs [models_def] >> irule constant >> simp [same_def,bad_def,fail_def,frame_def]
QED
Theorem normal_zero:
 ALOOKUP p i = SOME (ps,e) ∧ LENGTH ps = ar ⇒ normal 0 p i ar (λxs cb. ([],Timeout))
Proof
 rw [normal_def,goK_def] >> Cases_on ‘LENGTH xs = LENGTH ps’ >> fs [EQ_SYM_EQ] >> TRY (irule constant >> simp [same_def,frame_def,fail_def,bad_def] >> NO_TAC) >>
 simp [bounds_def,evalK_def]
QED


Theorem strong_frame:
 frame T w h ∧ frame F h t ⇒ frame F w t
Proof strip_tac >> irule compose_frame >> qexists_tac ‘h’ >> fs [frame_def]
QED
Theorem strict_chain:
 bounds T n w a f ∧
 (∀x h. frame T w h ⇒ bounds F n h (k x) (g x h)) ⇒
 bounds F n w (bind a k) (λm. nextK (f m) (λx h. g x h m))
Proof
 Cases_on ‘a’ >> Cases_on ‘r’ >> simp [bind_def,bounds_def,same_def] >>
 rpt strip_tac >> fs [] >>
 TRY (qpat_x_assum ‘m ≤ n’ assume_tac >> qpat_x_assum ‘∀i. i ≤ n ⇒ _’ (qspec_then ‘m’ mp_tac) >>
      Cases_on ‘f m’ >> simp [] >> rw [] >> simp [nextK_def] >> TRY (fs [frame_def] >> NO_TAC))
 >- (qexistsl_tac [‘b’,‘r’] >> Cases_on ‘r’ >> fs [nextK_def,frame_def])
 >- (first_x_assum (qspecl_then [‘d’,‘r'’] mp_tac) >> simp [] >> strip_tac >>
     first_x_assum (qspec_then ‘m’ mp_tac) >> simp [] >> rw [] >> simp [APPEND_ASSOC] >> disj2_tac >> irule strong_frame >> qexists_tac ‘r'’ >> simp [])
 >> Cases_on ‘r’ >> fs [] >> first_x_assum (qspecl_then [‘d’,‘r'’] mp_tac) >>
 simp [] >> strip_tac >> qexistsl_tac [‘b+b'’,‘r’] >> simp [APPEND_ASSOC] >>
 rw [] >> TRY (irule strong_frame >> qexists_tac ‘r'’ >> simp [] >> NO_TAC) >>
 ‘b ≤ m ∧ b' ≤ m’ by decide_tac >> simp [nextK_def]
QED


Theorem wait_one:
 FST (f 0) = Timeout ∧ bounds s n w a (λm. f (SUC m)) ⇒ bounds s n w a f
Proof strip_tac >> irule lower >> irule delay >> simp []
QED
Theorem weaken:
 models s (SUC n) p env e a ⇒ models s n p env e a
Proof rw [models_def] >> irule lower >> simp []
QED
Theorem transport:
 frame F w h ∧ h.events = w.events ∧ bounds F n h a f ⇒ bounds F n w a f
Proof
 simp [bounds_def,same_def] >> strip_tac >>
 ‘∀t. frame F h t ⇒ frame F w t’ by metis_tac [compose_frame] >>
 conj_tac >- (rw [] >> res_tac >> fs []) >>
 strip_tac >> res_tac >> qexistsl_tac [‘b’,‘r’] >> simp []
QED
Definition alloc_def:
 alloc i v body cap w = w with <|supply := if cap = [] then w.supply else SUC w.supply;
   heap := (if cap = [] then 2*i else 2*w.supply+1,(SOME v,body,cap))::w.heap |>
End
Theorem fresh_frame:
 frame F w (alloc i v b cap w) ∧ (alloc i v b cap w).events = w.events
Proof rw [frame_def,alloc_def] >> simp [ALOOKUP_def] >> rw [] >> pop_assum (mp_tac o AP_TERM “EVEN”) >> simp [GSYM ADD1,EVEN, EVEN_MULT]
QED
Theorem retained:
 cap ≠ [] ∧ frame F (alloc i v b cap w) h ⇒
 ALOOKUP h.heap (2*w.supply+1) = SOME (SOME v,b,cap)
Proof rw [frame_def,alloc_def] >> fs [] >> first_x_assum (qspec_then ‘w.supply’ mp_tac) >> simp [ALOOKUP_def]
QED
val _ = export_theory();
