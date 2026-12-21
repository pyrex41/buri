val pathCorrect=prove(
 “∀bs x n. goK (srcJ sourceO pathCode) 2 [encodePath bs;x] (2 * LENGTH bs + 6 + n) initial =
 (selectPath bs x,initial)”,
 Induct >> rpt gen_tac
 >- (‘2 * LENGTH ([]:bool list)+6+n=SUC(SUC(SUC(SUC(2+n))))’ by (simp [] >> decide_tac) >> PURE_REWRITE_TAC [selectPath] >> ASM_REWRITE_TAC [pathBase]) >>
 ‘2 * LENGTH (h::bs) + 6 + n = SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(2 * LENGTH bs+n))))))))’ by (simp [] >> decide_tac) >>
 ASM_REWRITE_TAC [pathStep,selectPath] >> Cases_on ‘x’ >> simp [] >>
 ‘SUC(SUC(SUC(SUC(SUC(SUC(n+2 * LENGTH bs))))))=2*LENGTH bs+6+n’ by decide_tac >> ASM_REWRITE_TAC []);
val total30=Define ‘outcome30 (q:functions,X:num->resultK) s ⇔
 (∃m. ∀k. m ≤ k ⇒ observeK (X k) = ([],s)) ∧
 (∀n. FST (X n) ≠ Timeout ⇒ observeK (X n) = ([],s))’;
val oi30=prove(“observeK (s,initial)=([],s)”,simp [observeK_def,initial_def]);
val transfer30=prove(
 “(∀n. tracks C n X Y) ∧ s ≠ Timeout ∧
 (∀n. X (m+n) = (s,initial)) ⇒ outcome30 (q,Y) s”,
 simp [tracks_def,follows_def,total30] >> strip_tac >> conj_tac
 >- (qpat_x_assum ‘∀n. _ ∧ _’ (qspec_then ‘m+m’ mp_tac) >> ASM_REWRITE_TAC [] >> simp [] >> strip_tac >>
     imp_res_tac agrees_observe >> qexists_tac ‘m'’ >> simp [] >> metis_tac [oi30]) >>
 rpt strip_tac >> res_tac >> imp_res_tac agrees_observe >>
 qpat_x_assum ‘∀k. _ ≤ k ⇒ X k = _’ (qspec_then ‘m+m'’ mp_tac) >>
 ASM_REWRITE_TAC [] >> simp [] >> metis_tac [oi30]);
val tracks30=prove(
 “∀i p r d x. specWF i ∧ specOnline i p r d ∧ specCheck i p r d ⇒
 ∃rel. ∀n. tracks rel n (SND (specRun i [p;x])) (SND (specRun r [x]))”,
 rpt gen_tac >> strip_tac >> drule_all entry_execution >>
 disch_then (qspec_then ‘x’ mp_tac) >> drule check_implies_closedBound >>
 simp [] >> rpt strip_tac >> qexists_tac ‘certBound (linkO i r d).srcH (linkO i r d).dstH (netH (linkO i r d))’ >>
 drule guardedBound >> simp [] >> metis_tac [timed_def,initial_related,closedBound_def]);
val semantics30=prove(
 “∀i p x s m. specInterpreter i ∧ s ≠ Timeout ∧
 (∀n. SND (specRun i [p;x]) (m+n)=(s,initial)) ⇒ outcome30 (specRun (specS i p) [x]) s”,
 rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [‘i’,‘p’] exact30) >>
 simp [] >> strip_tac >>
 mp_tac (Q.SPECL [‘i’,‘p’,‘specS i p’,‘d’,‘x’] tracks30) >>
 ‘specWF i’ by metis_tac [interp30,allocationWF_def] >> simp [] >> strip_tac >>
 Cases_on ‘specRun (specS i p) [x]’ >> fs [] >> metis_tac [transfer30]);
val nonTimeout30=prove(
 “∀bs x. selectPath bs x ≠ Timeout”,
 Induct >> simp [selectPath] >> rpt gen_tac >> Cases_on ‘x’ >> simp []);
val pathResidual=prove(
 “∀bs x. outcome30 (specRun (specS pathCode (encodePath bs)) [x]) (selectPath bs x)”,
 rpt gen_tac >> match_mp_tac (Q.SPECL [‘pathCode’,‘encodePath bs’,‘x’,‘selectPath bs x’,‘2*LENGTH (bs:bool list)+6’] semantics30) >>
 ‘∀s x k. SND (specRun pathCode [s;x]) k = goK (srcJ sourceO pathCode) 2 [s;x] k initial’ by simp [specRun_def] >>
 ASM_REWRITE_TAC [pathAdmit,nonTimeout30,pathCorrect]);
