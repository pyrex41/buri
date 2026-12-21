open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory HeapTheory;
val _=new_theory "Retiming";
Type resultK = “:status # world”
Definition follows_def:
 follows R (x:resultK) (Y:num->resultK) ⇔
 FST x ≠ Timeout ⇒ ∃y m. R x y ∧ ∀k. m ≤ k ⇒ Y k = y
End
Definition tracks_def:
 tracks C n X Y ⇔ follows (agrees C) (X n) Y ∧
   follows (λy x. agrees C x y) (Y n) X
End
Theorem follows_bind:
 (∀s w u t. R (s,w) (u,t) ⇔ s = u ∧ relW w t) ∧
 follows R x Y ∧
 (∀v w t. relW w t ⇒ follows R (f v w) (λk. g k v t)) ⇒
 follows R (nextK x f) (λk. nextK (Y k) (g k))
Proof
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [follows_def,nextK_def] >>
 rpt strip_tac >> Cases_on ‘y’ >> gvs [nextK_def]
 >- (qexistsl_tac [‘(Fault d,r')’,‘m’] >> simp [nextK_def])
 >- (first_x_assum (qspecl_then [‘d’,‘r’,‘r'’] mp_tac) >>
     simp [] >> strip_tac >> qexistsl_tac [‘y’,‘MAX m m'’] >>
     simp [nextK_def,arithmeticTheory.MAX_LE])
QED
Theorem tracks_bind:
 tracks C n X Y ∧
 (∀v w t. worlds C w t ⇒ tracks C n (λk. f k v w) (λk. g k v t)) ⇒
 tracks C n (λk. nextK (X k) (f k)) (λk. nextK (Y k) (g k))
Proof
 simp [tracks_def] >> strip_tac >> conj_tac >> irule follows_bind >> simp []
 >- (qexists_tac ‘worlds C’ >> simp [agrees_def])
 >> qexists_tac ‘λt w. worlds C w t’ >> simp [agrees_def,EQ_SYM_EQ]
QED
Theorem tracks_const:
 agrees C x y ⇒ tracks C n (λk. x) (λk. y)
Proof simp [tracks_def,follows_def] >> metis_tac []
QED
Theorem tracks_step:
 tracks C n (λk. X (SUC k)) (λk. Y (SUC k)) ⇒ tracks C (SUC n) X Y
Proof
 simp [tracks_def,follows_def] >> rpt strip_tac >>
 res_tac >- (qexistsl_tac [‘y’,‘SUC m’] >> simp [] >> Cases >> simp []) >> qexistsl_tac [‘x'’,‘SUC m’] >> simp [] >> Cases >> simp []
QED

Definition timed_def:
 timed C p q n l a r b ⇔ ∀w t. worlds C w t ⇒
   tracks C n (λk. evalK p k l a w) (λk. evalK q k r b t)
End
Theorem idle:
 timed C p q 0 l a r b
Proof simp [timed_def,tracks_def,follows_def,evalK_def]
QED
Theorem tracks_delay:
 tracks C n X Y ∧ tracks C (SUC n) X Y ∧ (∀k. Z (SUC k) = X k) ⇒
 tracks C (SUC n) Z Y
Proof
 simp [tracks_def,follows_def] >> rpt strip_tac >> res_tac
 >> qexistsl_tac [‘x’,‘SUC m’] >> simp [] >> Cases >> simp []
QED



Theorem tracks_trim:
 tracks C n X Y ∧ (FST (Z n) ≠ Timeout ⇒ Z n = X n) ∧
 (∀k. m ≤ k ⇒ Z k = X k) ⇒ tracks C n Z Y
Proof
 simp [tracks_def,follows_def] >> rpt strip_tac
 >- metis_tac []
 >> res_tac >> qexistsl_tac [‘x’,‘MAX m m'’] >> simp [arithmeticTheory.MAX_LE]
QED

val beginStep = rw [timed_def] >> irule tracks_step >> simp [evalK_def];
val bindStep = ho_match_mp_tac (GEN_ALL tracks_bind) >> BETA_TAC;
Theorem timed_pair:
 timed C p q n l a r b ∧ timed C p q n l c r d ⇒
 timed C p q (SUC n) l (More a c) r (More b d)
Proof
 strip_tac >> beginStep >> bindStep >> conj_tac
 >- metis_tac [timed_def] >>
 rpt strip_tac >> bindStep >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> irule tracks_const >> simp [agrees_def]
QED

Theorem timed_prim:
 timed C p q n l a r b ⇒ timed C p q (SUC n) l (Prim opn a) r (Prim opn b)
Proof
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> irule tracks_const >> metis_tac [primitive_sim]
QED
Theorem timed_local:
 timed C p q n l a r b ∧ (∀v. timed C p q n ((i,v)::l) c ((j,v)::r) d) ⇒
 timed C p q (SUC n) l (Local i a c) r (Local j b d)
Proof strip_tac >> beginStep >> bindStep >> metis_tac [timed_def]
QED
Theorem timed_seq:
 timed C p q n l a r b ∧ timed C p q n l c r d ⇒
 timed C p q (SUC n) l (SeqK a c) r (SeqK b d)
Proof strip_tac >> beginStep >> bindStep >> metis_tac [timed_def]
QED
Theorem timed_branch:
 timed C p q n l g r h ∧ timed C p q n l a r b ∧ timed C p q n l c r d ⇒
 timed C p q (SUC n) l (IfK g a c) r (IfK h b d)
Proof
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> Cases_on ‘v = Sym 1’ >> Cases_on ‘v = Sym 0’ >> simp [] >> TRY (irule tracks_const >> simp [bad_def,agrees_def] >> NO_TAC) >>
 metis_tac [timed_def]
QED
Definition reentry_def:
 reentry C p q n ⇔ ∀l r f xs. timed C p q n l (Enter f xs) r (Enter f xs)
End
Theorem timed_invoke:
 timed C p q n l a r b ∧ timed C p q n l c r d ∧ reentry C p q n ⇒
 timed C p q (SUC n) l (Invoke a c) r (Invoke b d)
Proof
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> bindStep >> metis_tac [timed_def,reentry_def]
QED
Theorem timed_enter:
 (∀l a r b. C l a r b ⇒ timed C p q n l a r b) ∧ reentry C p q n ⇒
 reentry C p q (SUC n)
Proof
 rw [reentry_def,timed_def] >> Cases_on ‘f’ >> irule tracks_step >>
 simp [evalK_def] >> TRY (irule tracks_const >> simp [agrees_def,bad_def] >> NO_TAC) >>
 ‘(ALOOKUP w.heap n' = NONE ∧ ALOOKUP t.heap n' = NONE) ∨
    ∃arg a l b r. ALOOKUP w.heap n' = SOME (arg,a,l) ∧
                  ALOOKUP t.heap n' = SOME (arg,b,r) ∧ opens C arg a l b r’
    by metis_tac [worlds_def] >>
 simp [] >- (irule tracks_const >> simp [bad_def,agrees_def]) >>
 Cases_on ‘arg’ >> Cases_on ‘xs’ >> fs [opens_def] >>
 TRY (irule tracks_const >> simp [agrees_def,bad_def] >> NO_TAC) >>
 TRY (metis_tac []) >> Cases_on ‘d0 = Nil’ >> simp [] >> TRY bindStep >> metis_tac [timed_def]
QED



Theorem timed_fixed:
 ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
 leaf l x = SOME s ∧ timed C p q n [(u,s)] a [] b ⇒
 timed C p q (SUC n) l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
Proof
 strip_tac >> rw [timed_def] >> irule tracks_step >>
 drule (GEN_ALL leaf_eval) >> strip_tac >>
 ‘(λk. evalK q (SUC k) r (Named j (Lit Nil)) t) = (λk. evalK q k [] b t)’ by
   (simp [FUN_EQ_THM] >> Cases >> simp [evalK_def,nextK_def,argsK_def]) >>
 BETA_TAC >> pop_assum SUBST1_TAC >>
 irule tracks_trim >> qexistsl_tac [‘λk. evalK p k [(u,s)] a w’,‘2’] >>
 BETA_TAC >> rpt conj_tac >> TRY (metis_tac [timed_def]) >>
 TRY (gen_tac >> strip_tac >> rename1 ‘2 ≤ k’ >> Cases_on ‘k’ >> fs [] >>
      Cases_on ‘n'’ >> fs [] >> simp [evalK_def,nextK_def,argsK_def] >> NO_TAC) >>
 Cases_on ‘n’ >> simp [evalK_def,nextK_def,argsK_def] >>
 Cases_on ‘n'’ >> simp [evalK_def,nextK_def,argsK_def]
QED

Theorem timed_call:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 LENGTH xs = LENGTH ys ∧ timed C p q n l args r rest ∧
 (∀vs. LENGTH vs = LENGTH xs ⇒ timed C p q n (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
 timed C p q (SUC n) l (Named i args) r (Named j rest)
Proof
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timed_def] >>
 rpt strip_tac >> Cases_on ‘LENGTH ys = LENGTH (argsK xs')’ >> simp [] >>
 TRY (irule tracks_const >> simp [bad_def,agrees_def] >> NO_TAC) >> metis_tac [timed_def]
QED
Theorem timed_select:
 leaf l g = SOME (if test then Sym 1 else Sym 0) ∧
 timed C p q n l (if test then a else b) r d ∧
 timed C p q (SUC n) l (if test then a else b) r d ⇒
 timed C p q (SUC n) l (IfK g a b) r d
Proof
 strip_tac >> rw [timed_def] >> irule tracks_delay >>
 qexists_tac ‘λk. evalK p k l (if test then a else b) w’ >>
 BETA_TAC >> rpt conj_tac >> Cases_on ‘test’ >> gvs [timed_def] >>
 TRY (metis_tac [] >> NO_TAC) >> drule (GEN_ALL leaf_eval) >> strip_tac >> Cases >> simp [evalK_def,nextK_def]
QED
val _=export_theory();


