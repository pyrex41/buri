val mapApply=prove(
 “lookup name rho = SOME (wireU w) ⇒
 exitU P rho (ECall (of_string "map") [lambdaU i;EVar name])
 (if tapeU w then Ret (wireU (enc (MAP shHead (argsK w)))) else badHdU)”,
 metis_tac [mapResult,value]);
val mapOK=prove(
 “tapeU w ∧ lookup name rho = SOME (wireU w) ⇒
 evU P rho (ECall (of_string "map") [lambdaU i;EVar name]) (wireU (enc (MAP shHead (argsK w))))”,
 strip_tac >> drule mapApply >> simp [success]);
val mapBad=prove(
 “¬tapeU w ∧ lookup name rho = SOME (wireU w) ⇒
 exitU P rho (ECall (of_string "map") [lambdaU i;EVar name]) (Throw (XPrim PHd))”,
 strip_tac >> drule mapApply >> simp [badHd]);
val verifyU=prove(
 “∀P p s r d w. specWF p ⇒
 callU P (of_string "cc.verify") [wireU p;wireU s;wireU r;wireU d;wireU w] (VBool (sc_verify p s r d w))”,
 simp [of_string_def] >> rpt strip_tac >> openU "cc.verify" >>
 Cases_on ‘tapeU w’
 >- (irule trapOK >> qexists_tac ‘wireU (enc (MAP shHead (argsK w)))’ >> conj_tac
 >- (irule (SIMP_RULE (srw_ss()) [lambda,of_string_def] mapOK) >> simp [lookup_def,textU]) >>
 proveEv [flat distinctU,flat rowU] >> simp [sc_verify_def]) >>
 ‘¬sc_verify p s r d w’ by metis_tac [reject] >> simp [] >>
 irule trapBad >> qexists_tac ‘XPrim PHd’ >>
 irule (SIMP_RULE (srw_ss()) [lambda,of_string_def] mapBad) >> qexists_tac ‘w’ >> fs [lookup_def,textU]);
