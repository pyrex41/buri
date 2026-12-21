val prepend6T=prove(“vecT C (values6 ps) n X Y ⇒
 vecT C (values6 (quoteD v::ps)) n (λk. nextK (X k) (λu h. (OK (Cell v u),h))) Y
”,
 strip_tac >>
 mp_tac (Q.INST [‘X’ |-> ‘X’,‘Y’ |-> ‘Y’,‘P’ |-> ‘values6 ps’,
   ‘Q’ |-> ‘values6 (quoteD v::ps)’,‘f’ |-> ‘λk u h. (OK (Cell v u),h)’,
   ‘g’ |-> ‘λk u h. (OK u,h)’] bindTV) >>
 simp [identity6,ETA_THM,postSame] >> disch_then irule >> rpt strip_tac >> irule vconstT >> metis_tac [vomit]);
val prune_run6T=prove(“∀ps xs ys obs. plan6 l ps xs ys obs ⇒
 ∀n. (∀a b m. MEM (a,b) obs ∧ m ≤ n ⇒ timedT C p q m l a r b) ⇒
 ∀w t. worlds C w t ⇒
 vecT C (values6 ps) n (λk. evalK p k l xs w) (λk. evalK q k r ys t)
”,
 ho_match_mp_tac (Q.SPEC ‘l’ plan6_ind) >> rpt conj_tac >> rpt strip_tac >>
 Cases_on ‘n’ >> TRY (irule idleV >> simp [] >> NO_TAC)
 >- (irule stepTV >> simp [evalK_def] >> irule vconstT >>
     simp [values6_def,prune_def,enc_def])
 >- (irule stepTV >> simp [evalK_def] >>
     ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘(=)’ >> (conj_tac >- postTac) >> simp [eqT] >>
     conj_tac >- (fs [timedT] >> metis_tac [LESS_EQ_SUC_REFL]) >>
     rpt strip_tac >> ho_match_mp_tac (GEN_ALL bindTV) >>
     qexists_tac ‘values6 ps’ >> (conj_tac >- postTac) >> conj_tac
     >- (first_x_assum irule >> simp [] >> rpt strip_tac >> fs [] >> metis_tac [LESS_EQ_SUC_REFL,LESS_EQ_TRANS]) >>
     rpt strip_tac >> irule vconstT >> metis_tac [vkeep])
 >> ‘ready5 p l a v’ by metis_tac [pure_run] >> fs [ready5_def] >>
 irule delayTV >>
 qexistsl_tac [‘λk. nextK (evalK p k l xs w) (λu h. (OK (Cell v u),h))’,‘m’,‘w’] >>
 rpt conj_tac >> TRY (postTac >> NO_TAC) >> TRY (ho_match_mp_tac (GEN_ALL prepend6T) >> first_x_assum irule >> simp [] >> metis_tac [LESS_EQ_SUC_REFL,LESS_EQ_TRANS] >> NO_TAC) >>
 gen_tac >> simp [Once evalK_def,pad5_def] >> rw [nextK_def]);
val prune_call6T=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timedT C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ⇒ timedT C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 rw [timedT] >> irule stepTT >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM eqT] >>
 ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘values6 ps’ >> (conj_tac >- postTac) >> conj_tac
 >- (irule prune_run6T >> metis_tac [timedT]) >>
 simp [values6_def,eqT] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []);
val liftCT=prove(“tracksT C n X Y ∧ (∀k v t. X k = (OK v,t) ⇒ satC pat v) ⇒
 vecT C (guardC pat) n X Y
”, simp [tracksT,vecT,vec_eq] >> metis_tac [liftC]);
val checked_vectorT=prove(“timedT C p q n l a r b ∧ checkC ctx a pat pf ∧ contextC ctx l ∧ worlds C w t ⇒
 vecT C (guardC pat) n (λk. evalK p k l a w) (λk. evalK q k r b t)
”,
 rw [timedT] >> irule liftCT >> simp [] >> metis_tac [checker_sound]);
val callCT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (ys,b) ∧ LENGTH xs = LENGTH ys ∧
 timedT C p q n l args r rest ∧ checkC ctx args pat pf ∧ contextC ctx l ∧
 (∀v. satC pat v ∧ LENGTH xs = LENGTH (argsK v) ⇒
      timedT C p q n (ZIP (xs,argsK v)) a (ZIP (ys,argsK v)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 strip_tac >> simp [timedT] >> rpt strip_tac >>
 irule stepTT >> simp [evalK_def] >> PURE_ONCE_REWRITE_TAC [GSYM eqT] >>
 ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘guardC pat’ >> (conj_tac >- postTac) >> conj_tac
 >- (irule checked_vectorT >> metis_tac []) >>
 simp [guardC_def,eqT] >> rpt strip_tac >>
 Cases_on ‘LENGTH ys = LENGTH (argsK xs')’ >> gvs [] >>
 TRY (irule constT >> simp [bad_def,agrees_def] >> NO_TAC) >>
 metis_tac [timedT]);
val liftBoundKT=prove(“vecT C (values6 ps) n X (λk. evalK q k r rest t) ⇒
 vecT C (retBoundK r ps rest) n X (λk. evalK q k r rest t)
”, simp [tracksT,vecT,vec_eq] >> metis_tac [liftBoundK]);
val dispatchBoundKT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timedT C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferBoundK r rest) (enc (prune ps vs)) ⇒ timedT C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 rw [timedT] >> irule stepTT >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM eqT] >>
 ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘retBoundK r ps rest’ >> (conj_tac >- postTac) >> conj_tac
 >- (irule liftBoundKT >> irule prune_run6T >> metis_tac [timedT]) >>
 simp [retBoundK_def,values6_def,eqT] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []);
val liftEnvHT=prove(“vecT C (values6 ps) n X (λk. evalK q k r rest t) ⇒
 vecT C (retEnvH r ps rest) n X (λk. evalK q k r rest t)
”, simp [tracksT,vecT,vec_eq] >> metis_tac [liftEnvH]);
val dispatchEnvHT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timedT C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferEnvH r rest) (enc (prune ps vs)) ⇒ timedT C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 rw [timedT] >> irule stepTT >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM eqT] >>
 ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘retEnvH r ps rest’ >> (conj_tac >- postTac) >> conj_tac
 >- (irule liftEnvHT >> irule prune_run6T >> metis_tac [timedT]) >>
 simp [retEnvH_def,values6_def,eqT] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []);
val liftFT=prove(“vecT C (values6 ps) n X Y ∧ (∀k v t. X k = (OK v,t) ⇒ satC pat v) ⇒
 vecT C (shapedF ps pat) n X Y
”, simp [tracksT,vecT,vec_eq] >> metis_tac [liftF]);
val mixed_callFT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧ checkC ctx args pat pf ∧ contextC ctx l ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timedT C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC pat (enc vs) ⇒ timedT C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 rw [timedT] >> irule stepTT >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM eqT] >>
 ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘shapedF ps pat’ >> (conj_tac >- postTac) >> conj_tac
 >- (irule liftFT >> reverse conj_tac >- (irule prune_run6T >> metis_tac [timedT]) >> metis_tac [checker_sound]) >>
 simp [shapedF_def,values6_def,eqT] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []);
val liftGT=prove(“vecT C (values6 ps) n X (λk. evalK q k r rest t) ⇒
 vecT C (retainedG ps rest) n X (λk. evalK q k r rest t)
”, simp [tracksT,vecT,vec_eq] >> metis_tac [liftG]);
val dispatchGT=prove(“ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timedT C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ∧ satC (inferG rest) (enc (prune ps vs)) ⇒ timedT C p q n (ZIP (xs,vs)) a
   (ZIP (prune ps xs,prune ps vs)) b) ⇒
 timedT C p q (SUC n) l (Named i args) r (Named j rest)
”,
 rw [timedT] >> irule stepTT >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM eqT] >>
 ho_match_mp_tac (GEN_ALL bindTV) >> qexists_tac ‘retainedG ps rest’ >> (conj_tac >- postTac) >> conj_tac
 >- (irule liftGT >> irule prune_run6T >> metis_tac [timedT]) >>
 simp [retainedG_def,values6_def,eqT] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘LENGTH (prune ps xs) = LENGTH (prune ps vs)’ by metis_tac [same_width] >>
 simp [] >> metis_tac []);
