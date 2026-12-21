val tracks30=prove(
 “∀i p r d x. specWF i ∧ specOnline i p r d ∧ specCheck i p r d ⇒
 ∃rel. ∀n. tracks rel n (SND (specRun i [p;x])) (SND (specRun r [x]))”,
 rpt gen_tac >> strip_tac >> drule_all entry_execution >>
 disch_then (qspec_then ‘x’ mp_tac) >> drule check_implies_closedBound >>
 simp [] >> rpt strip_tac >> qexists_tac ‘certBound (linkO i r d).srcH (linkO i r d).dstH (netH (linkO i r d))’ >>
 drule guardedBound >> simp [] >> metis_tac [timed_def,initial_related,closedBound_def]);
val driver31=prove(
 “∀i p r d. specOnline i p r d ⇒ ∃b h. h.events=[] ∧
 ∀k. b ≤ k ⇒ SND (specRun specSelf [i;p]) k = (OK (enc [rootKey p;r;d]),h)”,
 simp [specOnline_def,acalls_def,yields_def,specRun_def] >> rpt strip_tac >>
 mp_tac (Q.SPEC ‘b’ machine31) >> simp [normal_def] >>
 disch_then (qspecl_then [‘[i;p]’,‘initial’] mp_tac) >>
 simp [bounds_def,same_def,ret_def,initial_def] >> strip_tac >>
 Cases_on ‘r'’ >> fs [] >> metis_tac []);
val transfer31=prove(
 “(∀n. tracks C n X Y) ∧ h.events=[] ∧
 (∀k. b ≤ k ⇒ X k = (OK v,h)) ⇒ outcome30 (q,Y) (OK v)”,
 simp [tracks_def,follows_def,outcome30_def] >> strip_tac >>
 ‘observeK (OK v,h)=([],OK v)’ by simp [observeK_def] >> conj_tac
 >- (qpat_x_assum ‘∀n. _ ∧ _’ (qspec_then ‘b’ mp_tac) >> simp [] >> strip_tac >>
     imp_res_tac agrees_observe >> qexists_tac ‘m’ >> simp [] >> metis_tac []) >>
 rpt strip_tac >> res_tac >> imp_res_tac agrees_observe >>
 qpat_x_assum ‘∀k. _ ≤ k ⇒ X k = _’ (qspec_then ‘MAX b m’ mp_tac) >>
 simp [MAX_LE] >> metis_tac []);
val bundle31=Define ‘emits31 c p r d ⇔
 outcome30 (specRun c [p]) (OK (enc [rootKey p;r;d]))’;
val produces31=Define ‘specProduces c p r ⇔ ∃d. emits31 c p r d’;
val compiler31=prove(
 “∀i p r d. specOnline i p r d ⇒ emits31 (specS specSelf i) p r d”,
 rpt gen_tac >> strip_tac >> drule driver31 >> strip_tac >>
 mp_tac (Q.SPECL [‘specSelf’,‘i’] specialization_exact) >>
 simp [admitted31] >> strip_tac >>
 mp_tac (Q.SPECL [‘specSelf’,‘i’,‘specS specSelf i’,‘d'’,‘p’] tracks30) >>
 ‘specWF specSelf’ by metis_tac [admitted31,specInterpreter_def,allocationWF_def] >>
 simp [bundle31] >> strip_tac >> Cases_on ‘specRun (specS specSelf i) [p]’ >>
 fs [] >> metis_tac [transfer31]);
val resultUnique31=prove(
 “∀res s t. outcome30 res s ∧ outcome30 res t ⇒ s=t”,
 Cases >> simp [outcome30_def] >> rpt strip_tac >>
 qpat_x_assum ‘∀k. m ≤ k ⇒ _’ (qspec_then ‘MAX m m'’ mp_tac) >>
 qpat_x_assum ‘∀k. m' ≤ k ⇒ _’ (qspec_then ‘MAX m m'’ mp_tac) >>
 simp [MAX_LE] >> metis_tac [pairTheory.PAIR_EQ]);
val unique31=prove(
 “∀c p r d s e. emits31 c p r d ∧ emits31 c p s e ⇒ r=s ∧ d=e”,
 simp [bundle31] >> rpt gen_tac >> strip_tac >>
 ‘OK (enc [rootKey p;r;d])=OK (enc [rootKey p;s;e])’ by metis_tac [resultUnique31] >> fs [enc_def]);
val exact31=prove(
 “∀i p. specInterpreter i ⇒ ∃d.
 specCheck i p (specS i p) d ∧
 (∀r e. emits31 (specS specSelf i) p r e ⇔ r=specS i p ∧ e=d) ∧
 (∀r e. specOnline i p r e ⇔ r=specS i p ∧ e=d)”,
 rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [‘i’,‘p’] specialization_exact) >>
 simp [] >> strip_tac >> qexists_tac ‘d’ >> simp [] >> metis_tac [compiler31,unique31]);
val wfSelf=prove(“specWF specSelf”,metis_tac [admitted31,specInterpreter_def,allocationWF_def]);
val wfCompiled=prove(“∀i. residualWF (specS specSelf i)”,metis_tac [all_programs_first,admitted31]);
val produceAll=prove(
 “∀i p. specInterpreter i ⇒ specProduces (specS specSelf i) p (specS i p)”,
 simp [produces31] >> metis_tac [exact31]);
val second31=prove(
 “∀i. specInterpreter i ⇒ residualWF (specS specSelf i) ∧
 (∀p. specAdmissible i p ⇒ specProduces (specS specSelf i) p (specS i p))”,
 metis_tac [wfCompiled,produceAll]);
val third31=prove(
 “specWF specSelf ∧ residualWF (specS specSelf specSelf) ∧
 (∀i. specInterpreter i ⇒ specProduces (specS specSelf specSelf) i (specS specSelf i))”,
 metis_tac [wfSelf,wfCompiled,produceAll,admitted31]);
val disjoint31=prove(
 “∀i. ¬specWF (specS specSelf i)”,
 gen_tac >> mp_tac (Q.SPECL [‘specSelf’,‘i’] specialization_exact) >>
 simp [admitted31] >> metis_tac [wfSelf,residual_disjoint]);
val false31=prove(
 “¬(∀i. specInterpreter i ⇒ specWF (specS specSelf i) ∧
 (∀p. specAdmissible i p ⇒ specProduces (specS specSelf i) p (specS i p)))”,
 metis_tac [admitted31,disjoint31]);
val false32=prove(
 “¬(specWF specSelf ∧ specWF (specS specSelf specSelf) ∧
 (∀i. specInterpreter i ⇒ specProduces (specS specSelf specSelf) i (specS specSelf i)))”,
 metis_tac [disjoint31]);
val chain31=prove(
 “∀i p. specInterpreter i ⇒ ∃g c r dg dc dr.
 specOnline specSelf specSelf g dg ∧ specCheck specSelf specSelf g dg ∧
 emits31 g i c dc ∧ specCheck specSelf i c dc ∧
 emits31 c p r dr ∧ specCheck i p r dr ∧
 g=specS specSelf specSelf ∧ c=specS specSelf i ∧ r=specS i p ∧
 residualWF g ∧ residualWF c ∧ residualWF r ∧
 (∀x. specObsEq (specRun r [x]) (specRun i [p;x]))”,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [‘specSelf’,‘specSelf’] specialization_exact) >>
 mp_tac (Q.SPECL [‘specSelf’,‘i’] exact31) >>
 mp_tac (Q.SPECL [‘i’,‘p’] exact31) >>
 simp [admitted31,wfCompiled] >> rpt strip_tac >>
 metis_tac [all_programs_first]);
