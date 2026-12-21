open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
val _=new_theory "Admin";
Theorem right_delay:
 timed C p q n l a r b ∧ timed C p q (SUC n) l a r b ∧
 (∀k t. evalK q (SUC k) u d t = evalK q k r b t) ⇒
 timed C p q (SUC n) l a u d
Proof
 simp [timed_def,tracks_def,follows_def] >> rpt strip_tac >> res_tac >>
 qexistsl_tac [‘y’,‘SUC m’] >> simp [] >> Cases >> simp []
QED
Theorem marker_read:
 timed C p q n l a r b ∧ timed C p q (SUC n) l a r b ⇒
 timed C p q (SUC n) l a r (SeqK (Var z) b)
Proof
 strip_tac >> irule right_delay >> qexistsl_tac [‘b’,‘r’] >>
 simp [] >> Cases >> Cases_on ‘ALOOKUP r z’ >> simp [evalK_def,nextK_def]
QED
Theorem marker_let:
 timed C p q n l a ((z,Num 0)::r) b ∧ timed C p q (SUC n) l a ((z,Num 0)::r) b ⇒
 timed C p q (SUC n) l a r (Local z (Lit (Num 0)) b)
Proof
 strip_tac >> irule right_delay >> qexistsl_tac [‘b’,‘(z,Num 0)::r’] >>
 simp [] >> Cases >> simp [evalK_def,nextK_def]
QED
Definition rescue_def:
 rescue (s,w:world) k = case s of Fault d => k d w | _ => (s,w)
End
Theorem follows_rescue:
 (∀s w u t. R (s,w) (u,t) ⇔ s = u ∧ relW w t) ∧
 follows R x Y ∧
 (∀v w t. relW w t ⇒ follows R (f v w) (λk. g k v t)) ⇒
 follows R (rescue x f) (λk. rescue (Y k) (g k))
Proof
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [follows_def,rescue_def] >>
 rpt strip_tac >> Cases_on ‘y’ >> gvs [rescue_def]
 >- (first_x_assum (qspecl_then [‘d’,‘r’,‘r'’] mp_tac) >>
     simp [] >> strip_tac >> qexistsl_tac [‘y’,‘MAX m m'’] >>
     simp [rescue_def,MAX_LE])
 >> qexistsl_tac [‘(OK d,r')’,‘m’] >> simp [rescue_def]
QED
Theorem tracks_rescue:
 tracks C n X Y ∧
 (∀v w t. worlds C w t ⇒ tracks C n (λk. f k v w) (λk. g k v t)) ⇒
 tracks C n (λk. rescue (X k) (f k)) (λk. rescue (Y k) (g k))
Proof
 simp [tracks_def] >> strip_tac >> conj_tac >> irule follows_rescue >> simp []
 >- (qexists_tac ‘worlds C’ >> simp [agrees_def])
 >> qexists_tac ‘λt w. worlds C w t’ >> simp [agrees_def,EQ_SYM_EQ]
QED
Theorem trap_eq:
 evalK p (SUC n) l (Trap a b) w =
 rescue (evalK p n l a w)
   (λd h. nextK (evalK p n l b h) (λf. evalK p n l (Enter f (Cell d Nil))))
Proof simp [Once evalK_def] >> Cases_on ‘evalK p n l a w’ >> Cases_on ‘q’ >> simp [rescue_def]
QED
Theorem timed_trap:
 timed C p q n l a r b ∧ timed C p q n l c r d ∧ reentry C p q n ⇒
 timed C p q (SUC n) l (Trap a c) r (Trap b d)
Proof
 rw [timed_def] >> irule tracks_step >> simp [trap_eq] >>
 ho_match_mp_tac (GEN_ALL tracks_rescue) >> BETA_TAC >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> ho_match_mp_tac (GEN_ALL tracks_bind) >> BETA_TAC >>
 metis_tac [timed_def,reentry_def]
QED
val _=export_theory();

