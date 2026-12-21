open AdminTheory;
val ext29=Define ‘extends29 (x:world) (y:world) ⇔ ∃z. y.events=x.events ++ z’;
val post29=Define ‘post29 w (x:resultK) ⇔ extends29 w (SND x)’;
val refl29=prove(“extends29 w w”,simp [ext29]);
val trans29=prove(“extends29 w t ∧ extends29 t h ⇒ extends29 w h”,
 rw [ext29] >> metis_tac [APPEND_ASSOC]);
val postNext=prove(“post29 w x ∧ (∀v h. post29 h (f v h)) ⇒ post29 w (nextK x f)”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [nextK_def,post29] >> metis_tac [trans29]);
val postRescue=prove(“post29 w x ∧ (∀v h. post29 h (f v h)) ⇒ post29 w (rescue x f)”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [rescue_def,post29] >> metis_tac [trans29]);
val postStep=prove(“∀p xs w. post29 w (stepK p xs w)”,
 ho_match_mp_tac stepK_ind >> simp [stepK_def,liftK_def,post29,ext29,bad_def] >>
 rpt strip_tac >> BasicProvers.every_case_tac >> simp [bad_def]);
val postSame=prove(“post29 w (s,w) ∧ post29 w (bad w) ∧ post29 w (closeK i a b l w)”,
 simp [post29,bad_def,closeK_def,ext29]);
val postRules = rpt (FIRST [gen_tac,conj_tac,irule postNext,irule postRescue,
 CHANGED_TAC (simp [postSame,postStep]),BasicProvers.TOP_CASE_TAC]);
val postEval=prove(“∀n l e w. post29 w (evalK p n l e w)”,
 Induct >- simp [evalK_def,postSame] >> gen_tac >> Cases >> gen_tac >>
 TRY (PURE_ONCE_REWRITE_TAC [trap_eq]) >> simp [evalK_def] >> postRules);
val traceF=Define ‘traceF (x:resultK) (Y:num->resultK) ⇔
 ∃m. ∀k. m ≤ k ⇒ extends29 (SND x) (SND (Y k))’;
val vecT=Define ‘vecT C P n X Y ⇔ vec C P n X Y ∧ traceF (X n) Y ∧ traceF (Y n) X’;
val tracksT=Define ‘tracksT C = vecT C (=)’;
val timedT=Define ‘timedT C p q n l a r b ⇔ ∀w t. worlds C w t ⇒
 tracksT C n (λk. evalK p k l a w) (λk. evalK q k r b t)’;
val reentryT=Define ‘reentryT C p q n ⇔ ∀l r f xs. timedT C p q n l (Enter f xs) r (Enter f xs)’;
val eqT=prove(“vecT C (=) = tracksT C”,simp [tracksT]);
val postTail=prove(“(∀v h. post29 h (g v h)) ⇒ extends29 (SND (x:resultK)) (SND (nextK x g))”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [nextK_def,refl29,post29]);
val nextTrace=prove(
 “traceF x Y ∧ (∀k v h. post29 h (g k v h)) ∧ follows (ans6 relW P) x Y ∧
 (∀v u w t. relW w t ∧ P v u ⇒ traceF (f v w) (λk. g k u t)) ⇒
 traceF (nextK x f) (λk. nextK (Y k) (g k))”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [traceF,nextK_def,follows_def] >>
 rpt strip_tac >> TRY (qexists_tac ‘m’ >> rpt strip_tac >> irule trans29 >> qexists_tac ‘SND (Y k)’ >> simp [] >> irule postTail >> simp [] >> NO_TAC) >>
 Cases_on ‘y’ >> Cases_on ‘q’ >> gvs [ans6_def] >>
 first_x_assum (qspecl_then [‘d’,‘d'’,‘r’,‘r'’] mp_tac) >> simp [] >> strip_tac >>
 qexists_tac ‘MAX m' m''’ >> simp [MAX_LE,nextK_def]);
val bindTV=prove(
 “((∀k v h. post29 h (f k v h)) ∧ (∀k v h. post29 h (g k v h))) ∧
 vecT C P n X Y ∧ (∀v u w t. worlds C w t ∧ P v u ⇒ vecT C Q n (λk. f k v w) (λk. g k u t)) ⇒
 vecT C Q n (λk. nextK (X k) (f k)) (λk. nextK (Y k) (g k))”,
 simp [vecT] >> strip_tac >> conj_tac
 >- (ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘P’ >> simp []) >>
 fs [vec_def,ans_flip] >> conj_tac >> ho_match_mp_tac (GEN_ALL nextTrace) >> BETA_TAC
 >- (qexistsl_tac [‘worlds C’,‘P’] >> simp []) >>
 qexistsl_tac [‘λt w. worlds C w t’,‘λb a. P a b’] >> simp []);
val bindTT=(SIMP_RULE std_ss [eqT] (Q.INST [‘P’|->‘(=)’,‘Q’|->‘(=)’] bindTV));
val constT=prove(“agrees C x y ⇒ tracksT C n (λk. x) (λk. y)”,
 simp [tracksT,vecT,vec_eq] >> strip_tac >> conj_tac >- metis_tac [tracks_const] >>
 Cases_on ‘x’ >> Cases_on ‘y’ >> fs [agrees_def,worlds_def,traceF,ext29]);
val stepTV=prove(“vecT C P n (λk. X (SUC k)) (λk. Y (SUC k)) ⇒ vecT C P (SUC n) X Y”,
 simp [vecT,traceF] >> strip_tac >> conj_tac >- metis_tac [vec_step] >>
 conj_tac >- (qexists_tac ‘SUC m’ >> Cases >> simp []) >> qexists_tac ‘SUC m'’ >> Cases >> simp []);
val stepTT=REWRITE_RULE [eqT] (Q.INST [‘P’|->‘(=)’] stepTV);
val idleT=prove(“timedT C p q 0 l a r b”,
 simp [timedT,tracksT,vecT,vec_eq,tracks_def,follows_def,evalK_def,traceF] >>
 rpt strip_tac >> qexists_tac ‘0’ >> simp [] >>
 metis_tac [postEval,post29,trans29,worlds_def,ext29]);
