val later29=prove(“traceF x X ∧ (∀k. Z (SUC k) = X k) ⇒ traceF x Z”,
 simp [traceF] >> strip_tac >> qexists_tac ‘SUC m’ >> Cases >> simp []);
val delayTT=prove(“tracksT C n X Y ∧ tracksT C (SUC n) X Y ∧ (∀k. Z (SUC k)=X k) ⇒ tracksT C (SUC n) Z Y”,
 simp [tracksT,vecT,vec_eq] >> strip_tac >> simp [] >> metis_tac [tracks_delay,later29]);
val rightT=prove(“timedT C p q n l a r b ∧ timedT C p q (SUC n) l a r b ∧
 (∀k t. evalK q (SUC k) u d t = evalK q k r b t) ⇒ timedT C p q (SUC n) l a u d”,
 simp [timedT,tracksT,vecT,vec_eq] >> rpt gen_tac >> strip_tac >>
 ‘timed C p q (SUC n) l a u d’ by metis_tac [right_delay,timed_def] >>
 fs [timed_def] >> rpt strip_tac >> simp [] >> TRY (metis_tac [] >> NO_TAC) >>
 irule later29 >> qexists_tac ‘λk. evalK q k r b t’ >> simp []);
val trimTT=prove(“tracksT C n X Y ∧ (FST (Z n) ≠ Timeout ⇒ Z n = X n) ∧
 (∀k. m ≤ k ⇒ Z k = X k) ∧ extends29 (SND (Z n)) (SND (X n)) ⇒ tracksT C n Z Y”,
 simp [tracksT,vecT,vec_eq] >> strip_tac >> conj_tac >- metis_tac [tracks_trim] >>
 fs [traceF] >> conj_tac >- metis_tac [trans29] >>
 qexists_tac ‘MAX m m''’ >> simp [MAX_LE]);
val padTrace=prove(“traceF (X n) Y ∧ post29 w (X n) ⇒ traceF (pad5 a w X n) (pad5 b t Y)”,
 simp [traceF,post29,pad5_def] >> strip_tac >> qexists_tac ‘MAX b m’ >>
 simp [MAX_LE] >> rw [] >> metis_tac [trans29]);
val padTT=prove(“tracksT C n X Y ∧ post29 w (X n) ∧ post29 t (Y n) ⇒ tracksT C n (pad5 a w X) (pad5 b t Y)”,
 simp [tracksT,vecT,vec_eq] >> metis_tac [pad_tracks,padTrace]);
val delayTV=prove(“vecT C P n X Y ∧ vecT C P (SUC n) X Y ∧ (∀k. Z (SUC k) = pad5 m w X k) ∧ post29 w (X n) ⇒
 vecT C P (SUC n) Z Y”,
 simp [vecT] >> strip_tac >> conj_tac >- metis_tac [vec_delay] >>
 fs [traceF,post29,pad5_def] >> conj_tac >- (rw [] >> metis_tac [trans29]) >>
 qexists_tac ‘SUC (MAX m m'''' )’ >> Cases >> simp [MAX_LE]);
val idleV=prove(“worlds C w t ⇒ vecT C P 0 (λk. evalK p k l a w) (λk. evalK q k r b t)”,
 simp [vecT,vec_def,follows_def,evalK_def,traceF] >>
 rpt strip_tac >> qexists_tac ‘0’ >> simp [] >> metis_tac [postEval,post29,trans29,worlds_def,ext29]);
val vconstT=prove(“worlds C w t ∧ P v u ⇒ vecT C P n (λk. (OK v,w)) (λk. (OK u,t))”,
 simp [vecT,traceF] >> strip_tac >> conj_tac >- metis_tac [vconst] >> fs [ext29,worlds_def]);
val pureT=prove(“pure5 l a v ∧ pure5 r b v ⇒ timedT C p q n l a r b”,
 strip_tac >> simp [timedT,tracksT,vecT,vec_eq] >> rpt gen_tac >> strip_tac >>
 conj_tac >- metis_tac [pure_timed,timed_def] >>
 ‘ready5 p l a v ∧ ready5 q r b v’ by metis_tac [pure_run] >>
 fs [ready5_def,traceF,worlds_def,ext29] >> conj_tac >> qexists_tac ‘0’ >>
 rw [] >> simp []);
val postTac = rpt (FIRST [gen_tac,conj_tac,irule postNext,
 CHANGED_TAC (simp [postSame,postStep,postEval]),BasicProvers.TOP_CASE_TAC]);
val beginStep = rw [timedT] >> irule stepTT >> simp [evalK_def];
val bindStep = ho_match_mp_tac (GEN_ALL bindTT) >> BETA_TAC >> (conj_tac >- postTac);
val postPrefix=REWRITE_RULE [post29] postEval;
