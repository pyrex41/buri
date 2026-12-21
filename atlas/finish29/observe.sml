val seen29=Define ‘seen29 (X:num->resultK) pref ⇔ ∃n z. (SND (X n)).events=pref ++ z’;
val extendSeen=prove(“(∀n. traceF (X n) Y) ∧ seen29 X pref ⇒ seen29 Y pref”,
 simp [seen29,traceF,ext29] >> strip_tac >>
 first_x_assum (qspec_then ‘n’ strip_assume_tac) >>
 first_x_assum (qspec_then ‘m’ mp_tac) >> simp [] >> metis_tac [APPEND_ASSOC]);
val prefix29=Define ‘
 (prefix29 p X log ([]:request list) out pref ⇔ log=out ∧ seen29 X pref) ∧
 (prefix29 p X log (ask::ks) out pref ⇔
   ∃n. FST (X n) ≠ Timeout ∧
      let hist=observeK (X n)::log; cmd=ask hist in
        prefix29 p (λk. evalK p k [] (Enter (FST cmd) (SND cmd)) (SND (X n))) hist ks out pref)’;
val completeT=prove(“(∀n. tracksT C n X Y) ⇒ ∀n. tracks C n X Y”,
 simp [tracksT,vecT,vec_eq]);
val clientStep=prove(“
 (∀n. tracks C n X Y) ∧
 (∀w t log. worlds C w t ⇒ (leftP w log ⇔ rightP t log)) ⇒
 ((∃n. FST (X n) ≠ Timeout ∧ leftP (SND (X n)) (observeK (X n)::log)) ⇔
  (∃m. FST (Y m) ≠ Timeout ∧ rightP (SND (Y m)) (observeK (Y m)::log)))
”,
 strip_tac >> drule finite_witness >> strip_tac >> eq_tac >> strip_tac >>
 res_tac >> imp_res_tac agrees_observe >> imp_res_tac status_agrees >>
 imp_res_tac final_world
 >- (qexists_tac ‘m’ >> gvs [] >> metis_tac [])
 >> qexists_tac ‘m'’ >> gvs [] >> metis_tac []
);
val dialogueT=prove(
 “(∀n. reentryT C p q n) ⇒
 ∀ks X Y log. (∀n. tracksT C n X Y) ⇒
 (prefix29 p X log ks out pref ⇔ prefix29 q Y log ks out pref)”,
 strip_tac >> Induct
 >- (simp [prefix29,tracksT,vecT] >> metis_tac [extendSeen]) >>
 simp [prefix29] >> rpt gen_tac >> strip_tac >>
 ho_match_mp_tac (GEN_ALL (Q.INST [‘leftP’|->‘λw hist. prefix29 p (λk. evalK p k [] (Enter (FST (h hist)) (SND (h hist))) w) hist ks out pref’,
 ‘rightP’|->‘λw hist. prefix29 q (λk. evalK q k [] (Enter (FST (h hist)) (SND (h hist))) w) hist ks out pref’] clientStep |> BETA_RULE)) >>
 qexists_tac ‘C’ >> BETA_TAC >> conj_tac >- metis_tac [completeT] >>
 rpt strip_tac >> first_x_assum irule >> metis_tac [reentryT,timedT]);
val prefixesBound=prove(
 “closedBound p q N ∧ certBound p q N l a r b ∧ worlds (certBound p q N) w t ⇒
 ∀ks out pref. prefix29 p (λk. evalK p k l a w) [] ks out pref ⇔
 prefix29 q (λk. evalK q k r b t) [] ks out pref”,
 strip_tac >> drule guardedBoundT >> strip_tac >> rpt gen_tac >>
 irule (REWRITE_RULE [AND_IMP_INTRO] (SPEC_ALL (UNDISCH dialogueT)) |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO]) >> qexists_tac ‘certBound p q N’ >> metis_tac [timedT]);

val obs29=Define ‘specObsEq (p,X) (q,Y) ⇔
 (∀ks out. replay p X ks out ⇔ replay q Y ks out) ∧
 (∀ks out pref. prefix29 p X [] ks out pref ⇔ prefix29 q Y [] ks out pref)’;
val divergence29=prove(
 “∀p q X Y. specObsEq (p,X) (q,Y) ⇒
 ((∀n. FST (X n) = Timeout) ⇔ (∀n. FST (Y n) = Timeout))”,
 simp [obs29] >> rpt gen_tac >> strip_tac >>
 qpat_x_assum ‘∀ks out. replay _ _ _ _ ⇔ _’ (qspec_then ‘[]’ mp_tac) >>
 simp [replay_def,dialogue_def] >> metis_tac []);
