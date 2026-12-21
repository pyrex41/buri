val mapFn=fetchU "map";
val mkCons=prove(“evU P rho a (wireU x) ∧ evU P rho b (wireU y) ⇒
 exitU P rho (ECall [0] [a;b]) (Ret (wireU (Cell x y)))”,
 simp [success,wire,ev] >> metis_tac [consB,abiR,ready]);
val combine=prove(
 “exitU P rho a (if ok then Ret (wireU x) else badHdU) ∧
 exitU P rho b (if flag then Ret (wireU y) else badHdU) ⇒
 exitU P rho (ECall [0] [a;b]) (if ok ∧ flag then Ret (wireU (Cell x y)) else badHdU)”,
 Cases_on ‘ok’ >> Cases_on ‘flag’ >> simp [success] >> metis_tac [consFail,mkCons,success]);
val mapGuard=prove(
 “evU P [([0],f);([1],wireU w)] (ECall [1] [EVar [1];ENil]) (VBool (w=Nil))”,
 proveEv slots >> simp []);
val mapRun=prove(
 “∀w. exitU P [([0],funU i env);([1],wireU w)] mapU
 (if tapeU w then Ret (wireU (enc (MAP shHead (argsK w)))) else badHdU)”,
 Induct >> rpt strip_tac >> PURE_REWRITE_TAC [mapBody] >> irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] outIf) mapGuard) >>
 simp (argsK_def::enc_def::success::nilU::shape::badSpine::short) >>
 irule combine >> conj_tac
 >- (irule appHead >> conj_tac >- (qexistsl_tac [‘env’,‘i’] >> simp [value,lookup_def,textU]) >>
 proveEv slots >> simp short) >>
 irule outCall >> qexistsl_tac [‘mapU’,‘[0]’,‘[1]’,‘funU i env’,‘wireU w'’] >>
 simp [value,lookup_def,textU,of_string_def,mapFn] >> proveEv slots >> simp short);
val mapResult=prove(
 “evU P rho a (wireU w) ⇒
 exitU P rho (ECall (of_string "map") [lambdaU i;a])
 (if tapeU w then Ret (wireU (enc (MAP shHead (argsK w)))) else badHdU)”,
 strip_tac >> irule outCall >> qexistsl_tac [‘mapU’,‘[0]’,‘[1]’,‘funU i rho’,‘wireU w’] >>
 simp [mapRun,lambdaEval,of_string_def,mapFn]);
