val resTail=prove(“(∀v h. post29 h (g v h)) ⇒ extends29 (SND (x:resultK)) (SND (rescue x g))”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [rescue_def,refl29,post29]);
val resTrace=prove(
 “traceF x Y ∧ (∀k v h. post29 h (g k v h)) ∧ follows (ans6 relW P) x Y ∧
 (∀v w t. relW w t ⇒ traceF (f v w) (λk. g k v t)) ⇒
 traceF (rescue x f) (λk. rescue (Y k) (g k))”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [traceF,rescue_def,follows_def] >>
 rpt strip_tac >> TRY (qexists_tac ‘m’ >> rpt strip_tac >> irule trans29 >> qexists_tac ‘SND (Y k)’ >> simp [] >> irule resTail >> simp [] >> NO_TAC) >>
 Cases_on ‘y’ >> Cases_on ‘q’ >> gvs [ans6_def] >>
 first_x_assum (qspecl_then [‘d’,‘r’,‘r'’] mp_tac) >> simp [] >> strip_tac >>
 qexists_tac ‘MAX m' m''’ >> simp [MAX_LE,rescue_def]);
val rescueTT=prove(
 “((∀k v h. post29 h (f k v h)) ∧ (∀k v h. post29 h (g k v h))) ∧
 tracksT C n X Y ∧ (∀v w t. worlds C w t ⇒ tracksT C n (λk. f k v w) (λk. g k v t)) ⇒
 tracksT C n (λk. rescue (X k) (f k)) (λk. rescue (Y k) (g k))”,
 simp [tracksT,vecT] >> strip_tac >> conj_tac
 >- (fs [vec_eq] >> ho_match_mp_tac (GEN_ALL tracks_rescue) >> simp []) >>
 fs [vec_def,ans_flip] >> conj_tac >> ho_match_mp_tac (GEN_ALL resTrace) >> BETA_TAC
 >- (qexistsl_tac [‘worlds C’,‘(=)’] >> simp []) >>
 qexistsl_tac [‘λt w. worlds C w t’,‘λb a. a=b’] >> simp []);
