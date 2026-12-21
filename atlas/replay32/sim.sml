open ClockTheory;
val inv=prove(
 “nextK x g=(OK z,t) ⇔ ∃v w. x=(OK v,w) ∧ g v w=(OK z,t)”,
 Cases_on ‘x’ >> Cases_on ‘q’ >> simp [nextK_def]);
val guard=prove(
 “readyR P s ∧ goesB P s rho e (wireB g) ⇒
 goesB P s rho (ECall [1] [e;ESym [1]]) (VBool (g=Sym 1))”,
 strip_tac >> irule equalB >> simp [abiR] >>
 simp [wire,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val simulate=prove(
 “P.stack_limit=NONE ∧ okR prog ⇒
 ∀n ps xs e w v t. LENGTH ps=LENGTH (argsK xs) ∧ safeR e ∧
 evalK prog n (ZIP (ps,argsK xs)) e w=(OK v,t) ⇒
 goesB P (installR ks prog) [([0],wireB xs)] (emitR ps e) (wireB v)”,
 strip_tac >> ‘readyR P (installR ks prog)’ by metis_tac [installed] >>
 Induct >- simp [evalK_def] >>
 rpt gen_tac >> Cases_on ‘e’ >> simp [supported,lowering,evalK_def,inv] >> rpt strip_tac >> gvs []
 >- metis_tac [litOK,abiR]
 >- (‘goesB P (installR ks prog) [([0],wireB xs)] (EVar [0]) (wireB xs)’ by
 (irule varOK >> simp [lookup_def,text_eqb_def]) >>
 drule_all getOK >> disch_then (qspec_then ‘n'’ mp_tac) >>
 Cases_on ‘ALOOKUP (ZIP (ps,argsK xs)) n'’ >> gvs [])
 >- (irule choose >> simp [] >> qexists_tac ‘v'=Sym 1’ >>
 conj_tac >- (irule guard >> metis_tac []) >>
 BasicProvers.EVERY_CASE_TAC >> gvs [bad_def] >> metis_tac [])
 >- (BasicProvers.EVERY_CASE_TAC >> gvs [bad_def] >> irule jump >>
 simp [] >> metis_tac [okBody,linked])
 >- (irule primOK >> metis_tac [])
 >- (irule primOK >> metis_tac [])
 >- (simp [wire] >> irule consB >> metis_tac [abiR])
 >> metis_tac [litOK,abiR]);
val namedR=prove(
 “P.stack_limit=NONE ∧ okR prog ∧ goK prog f xs n w=(OK v,t) ∧
 goesB P (installR ks prog) rho e (wireB (enc xs)) ⇒
 goesB P (installR ks prog) rho (ECall [10;f] [e]) (wireB v)”,
 simp [goK_def] >> rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> gvs [bad_def] >>
 mp_tac (Q.INST [‘prog’|->‘prog’,‘P’|->‘P’,‘ks’|->‘ks’] simulate) >> simp [] >> disch_then (qspecl_then [‘n’,‘q’,‘enc xs’,‘r’,‘w’,‘v’,‘t’] mp_tac) >>
 simp [unpack5] >> metis_tac [jump,installed,linked,okBody]);
val normalR=prove(
 “normal n prog f ar fnc ∧ LENGTH xs=ar ∧ fnc xs unused=Specialize$ret v ⇒
 ∃depth h. goK prog f xs depth initial=(OK v,h)”,
 simp [normal_def] >> rpt strip_tac >>
 qpat_x_assum ‘∀xs w. _’ (qspecl_then [‘xs’,‘initial’] mp_tac) >>
 simp [bounds_def,same_def,SpecializeTheory.ret_def] >> strip_tac >>
 Cases_on ‘r’ >> gvs [] >> metis_tac [LESS_EQ_REFL]);
val selectN=GEN_ALL (List.nth(CONJUNCTS (SPEC_ALL self31_machine),5));
val collectN=GEN_ALL (List.nth(CONJUNCTS (SPEC_ALL self31_machine),7));
