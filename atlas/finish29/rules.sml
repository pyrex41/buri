val timed_pairT=prove(“timedT C p q n l a r b ∧ timedT C p q n l c r d ⇒
 timedT C p q (SUC n) l (More a c) r (More b d)
”,
 strip_tac >> beginStep >> bindStep >> conj_tac
 >- metis_tac [timedT] >>
 rpt strip_tac >> bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> irule constT >> simp [agrees_def]);
val timed_primT=prove(“timedT C p q n l a r b ⇒ timedT C p q (SUC n) l (Prim opn a) r (Prim opn b)
”,
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> irule constT >> metis_tac [primitive_sim]);
val timed_localT=prove(“timedT C p q n l a r b ∧ (∀v. timedT C p q n ((i,v)::l) c ((j,v)::r) d) ⇒
 timedT C p q (SUC n) l (Local i a c) r (Local j b d)
”, strip_tac >> beginStep >> bindStep >> metis_tac [timedT]);
val timed_seqT=prove(“timedT C p q n l a r b ∧ timedT C p q n l c r d ⇒
 timedT C p q (SUC n) l (SeqK a c) r (SeqK b d)
”, strip_tac >> beginStep >> bindStep >> metis_tac [timedT]);
val timed_branchT=prove(“timedT C p q n l g r h ∧ timedT C p q n l a r b ∧ timedT C p q n l c r d ⇒
 timedT C p q (SUC n) l (IfK g a c) r (IfK h b d)
”,
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> rename1 ‘if zz = Sym 1 then _ else _’ >> Cases_on ‘zz = Sym 1’ >> Cases_on ‘zz = Sym 0’ >> simp [] >> TRY (irule constT >> simp [bad_def,agrees_def] >> NO_TAC) >>
 metis_tac [timedT]);
val timed_invokeT=prove(“timedT C p q n l a r b ∧ timedT C p q n l c r d ∧ reentryT C p q n ⇒
 timedT C p q (SUC n) l (Invoke a c) r (Invoke b d)
”,
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> bindStep >> metis_tac [timedT,reentryT]);
val timed_enterT=prove(“(∀l a r b. C l a r b ⇒ timedT C p q n l a r b) ∧ reentryT C p q n ⇒
 reentryT C p q (SUC n)
”,
 rw [reentryT,timedT] >> Cases_on ‘f’ >> irule stepTT >>
 simp [evalK_def] >> TRY (irule constT >> simp [agrees_def,bad_def] >> NO_TAC) >>
 ‘(ALOOKUP w.heap n' = NONE ∧ ALOOKUP t.heap n' = NONE) ∨
    ∃arg a l b r. ALOOKUP w.heap n' = SOME (arg,a,l) ∧
                  ALOOKUP t.heap n' = SOME (arg,b,r) ∧ opens C arg a l b r’
    by metis_tac [worlds_def] >>
 simp [] >- (irule constT >> simp [bad_def,agrees_def]) >>
 Cases_on ‘arg’ >> Cases_on ‘xs’ >> fs [opens_def] >>
 TRY (irule constT >> simp [agrees_def,bad_def] >> NO_TAC) >>
 TRY (metis_tac []) >> Cases_on ‘d0 = Nil’ >> simp [] >> TRY bindStep >> metis_tac [timedT]);
val timed_callT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 LENGTH xs = LENGTH ys ∧ timedT C p q n l args r rest ∧
 (∀vs. LENGTH vs = LENGTH xs ⇒ timedT C p q n (ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 strip_tac >> beginStep >> bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> Cases_on ‘LENGTH ys = LENGTH (argsK xs')’ >> simp [] >>
 TRY (irule constT >> simp [bad_def,agrees_def] >> NO_TAC) >> metis_tac [timedT]);
val timed_selectT=prove(“leaf l g = SOME (if test then Sym 1 else Sym 0) ∧
 timedT C p q n l (if test then a else b) r d ∧
 timedT C p q (SUC n) l (if test then a else b) r d ⇒
 timedT C p q (SUC n) l (IfK g a b) r d
”,
 strip_tac >> rw [timedT] >> irule delayTT >>
 qexists_tac ‘λk. evalK p k l (if test then a else b) w’ >>
 BETA_TAC >> rpt conj_tac >> Cases_on ‘test’ >> gvs [timedT] >>
 TRY (metis_tac [] >> NO_TAC) >> drule (GEN_ALL leaf_eval) >> strip_tac >> Cases >> simp [evalK_def,nextK_def]);
val timed_fixedT=prove(“ALOOKUP p i = SOME ([u],a) ∧ ALOOKUP q j = SOME ([],b) ∧
 leaf l x = SOME s ∧ timedT C p q n [(u,s)] a [] b ⇒
 timedT C p q (SUC n) l (Named i (More x (Lit Nil))) r (Named j (Lit Nil))
”,
 strip_tac >> rw [timedT] >> irule stepTT >>
 drule (GEN_ALL leaf_eval) >> strip_tac >>
 ‘(λk. evalK q (SUC k) r (Named j (Lit Nil)) t) = (λk. evalK q k [] b t)’ by
   (simp [FUN_EQ_THM] >> Cases >> simp [evalK_def,nextK_def,argsK_def,refl29,postPrefix]) >>
 BETA_TAC >> pop_assum SUBST1_TAC >>
 irule trimTT >> qexistsl_tac [‘λk. evalK p k [(u,s)] a w’,‘2’] >>
 BETA_TAC >> rpt conj_tac >> TRY (metis_tac [timedT]) >>
 TRY (gen_tac >> strip_tac >> rename1 ‘2 ≤ k’ >> Cases_on ‘k’ >> fs [] >>
      Cases_on ‘n'’ >> fs [] >> simp [evalK_def,nextK_def,argsK_def,refl29,postPrefix] >> NO_TAC) >>
 Cases_on ‘n’ >> simp [evalK_def,nextK_def,argsK_def,refl29,postPrefix] >>
 Cases_on ‘n'’ >> simp [evalK_def,nextK_def,argsK_def,refl29,postPrefix] >> mp_tac (Q.SPECL [‘SUC 0’,‘[(u,s)]’,‘a’,‘w’] postPrefix) >> simp [evalK_def,nextK_def,argsK_def]);
val marker_readT=prove(“timedT C p q n l a r b ∧ timedT C p q (SUC n) l a r b ⇒
 timedT C p q (SUC n) l a r (SeqK (Var z) b)
”,
 strip_tac >> irule rightT >> qexistsl_tac [‘b’,‘r’] >>
 simp [] >> Cases >> Cases_on ‘ALOOKUP r z’ >> simp [evalK_def,nextK_def]);
val marker_letT=prove(“timedT C p q n l a ((z,Num 0)::r) b ∧ timedT C p q (SUC n) l a ((z,Num 0)::r) b ⇒
 timedT C p q (SUC n) l a r (Local z (Lit (Num 0)) b)
”,
 strip_tac >> irule rightT >> qexistsl_tac [‘b’,‘(z,Num 0)::r’] >>
 simp [] >> Cases >> simp [evalK_def,nextK_def]);
val timed_trapT=prove(“timedT C p q n l a r b ∧ timedT C p q n l c r d ∧ reentryT C p q n ⇒
 timedT C p q (SUC n) l (Trap a c) r (Trap b d)
”,
 rw [timedT] >> irule stepTT >> simp [trap_eq] >>
 ho_match_mp_tac (GEN_ALL rescueTT) >> BETA_TAC >> (conj_tac >- postTac) >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> bindStep >>
 metis_tac [timedT,reentryT]);
val delay_viewT=prove(“timedT C p q n l a r b ∧ timedT C p q (SUC n) l a r b ⇒
 timedT C p q (SUC n) l (View a) r b
”,
 rw [timedT] >> irule delayTT >>
 qexists_tac ‘λk. evalK p k l a w’ >> simp [Once evalK_def] >> metis_tac [timedT]);
val timed_dropT=prove(“ALOOKUP p i = SOME (u::xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 leaf l x = SOME s ∧ LENGTH xs = LENGTH ys ∧
 timedT C p q n l (View args) r rest ∧
 (∀vs. LENGTH vs = LENGTH xs ⇒ timedT C p q n ((u,s)::ZIP (xs,vs)) a (ZIP (ys,vs)) b) ⇒
 timedT C p q (SUC n) l (Named i (More x args)) r (Named j rest)
”,
 rw [timedT] >> irule stepTT >> BETA_TAC >>
 drule_all (GEN_ALL drop_static) >> strip_tac >>
 simp [Once evalK_def] >>
 bindStep >> conj_tac >- metis_tac [timedT] >>
 rpt strip_tac >> Cases_on ‘LENGTH ys = LENGTH (argsK xs')’ >> simp [] >>
 TRY (irule constT >> simp [bad_def,agrees_def] >> NO_TAC) >> metis_tac [timedT]);
val specialized_callT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧
 pure5 l e v ∧ pure5 r f u ∧ LENGTH xs = LENGTH (argsK v) ∧ LENGTH ys = LENGTH (argsK u) ∧
 timedT C p q n (ZIP (xs,argsK v)) a (ZIP (ys,argsK u)) b ⇒
 timedT C p q (SUC n) l (Named i e) r (Named j f)
”,
 rw [timedT] >> irule stepTT >>
 drule_all (GEN_ALL call_pad) >> strip_tac >>
 ‘∃z. ∀h. (λk. evalK q (SUC k) r (Named j f) h) =
   pad5 z h (λk. evalK q k (ZIP (ys,argsK u)) b h)’ by metis_tac [call_pad] >>
 ‘∃z. ∀h. (λk. evalK p (SUC k) l (Named i e) h) =
   pad5 z h (λk. evalK p k (ZIP (xs,argsK v)) a h)’ by metis_tac [call_pad] >>
 simp [] >> irule padTT >> simp [postEval] >> metis_tac [timedT]);
val pure_selectT=prove(“pure5 l g (if test then Sym 1 else Sym 0) ∧
 timedT C p q n l (if test then a else b) r d ∧
 timedT C p q (SUC n) l (if test then a else b) r d ⇒
 timedT C p q (SUC n) l (IfK g a b) r d
”,
 strip_tac >>
 ‘ready5 p l g (if test then Sym 1 else Sym 0)’ by metis_tac [pure_run] >>
 fs [ready5_def] >> simp [timedT] >> rpt strip_tac >>
 irule trimTT >>
 qexistsl_tac [‘λk. evalK p k l (View (if test then a else b)) w’,‘SUC m’] >>
 BETA_TAC >> rpt conj_tac >> TRY (simp [evalK_def] >> rw [nextK_def] >> gvs [nextK_def,postPrefix,refl29] >> NO_TAC)

 >- (Cases >> simp [evalK_def] >> rw [nextK_def] >> gvs [nextK_def])

 >> drule_all (GEN_ALL delay_viewT) >> simp [timedT] >> metis_tac []);
