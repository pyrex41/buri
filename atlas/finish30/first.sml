val symbol30=prove(
 “∀ds. ds ≠ [] ⇒ ∃i. entry29 (tableI ds)=Sym i”,
 Induct >> simp [] >> gen_tac >> PairCases_on ‘h’ >>
 Cases_on ‘ds’ >> fs [entry29_def,tableI_def,rowD_def,argsK_def,splitJ_def] >>
 PairCases_on ‘h’ >> fs [tableI_def,argsK_def]);
val mismatch30=prove(
 “∀i p r d. specWF i ∧ specOnline i p r d ⇒ ¬specWF r”,
 rpt gen_tac >> strip_tac >> drule_all residual_entry >> strip_tac >>
 simp [specWF_def] >> rpt strip_tac >> Cases_on ‘ds’ >> gvs [ALOOKUP_def] >>
 mp_tac (Q.SPEC ‘h::t’ symbol30) >> simp [rootKey_def,enc_def]);
val projection30=prove(
 “∀i p. specInterpreter i ⇒ specAdmissible i p ∧ residualWF (specS i p) ∧
 (∀x. specObsEq (specRun (specS i p) [x]) (specRun i [p;x]))”,
 rpt gen_tac >> strip_tac >> mp_tac (Q.SPECL [‘i’,‘p’] exact30) >>
 simp [] >> metis_tac [admission30,rows30,interp30,allocationWF_def]);
val first30=prove(
 “∀i p. specInterpreter i ∧ specAdmissible i p ⇒ residualWF (specS i p) ∧
 (∀x. specObsEq (specRun (specS i p) [x]) (specRun i [p;x]))”,
 metis_tac [projection30]);
val public30=prove(
 “∀src i p. publicO src=SOME i ⇒ specInterpreter i ∧ specAdmissible i p ∧
 residualWF (specS i p) ∧ (∀x. specObsEq (specRun (specS i p) [x]) (specRun i [p;x]))”,
 metis_tac [projection30,public_allocationWF,interp30]);
