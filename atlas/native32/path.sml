val pathU=prove(“∀a b c. callU P (of_string "cc.path") [wireU a;wireU b;wireU c] (wireU (sc_path a b c))”,
 simp [of_string_def] >> ho_match_mp_tac sc_path_ind >>
 rpt conj_tac >> rpt gen_tac >> openU "cc.path" >>
 condTac [] >> TRY(condTac []) >> TRY(condTac []) >>
 TRY(decideU [flat lenU]) >> rpt strip_tac >>
 proveEv [] >> simp (sc_path_def::short) >> rw [] >> fs []);
val symEval=prove(“evU P rho (ESym x) (VSym x)”,simp [ev,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val emptyCall=prove(“lookup g machineU.gfuns=SOME (FUser [i;j;l] b) ⇒
 evU P rho (ECall g []) (VPartial g [])”,
 simp [ev,goes] >> rpt strip_tac >> irule oneB >> simp [next_def,eval_move_def,call_named_def]);
val fnSelect=fetchU "cc.select" and fnCollect=fetchU "cc.collect";
val eqSym=prove(“callU P [1] [VSym x;VSym y] (VBool (x=y))”, simp (kl_eq_def::Once eq_depth_def::eq_go_def::opaque_value_def::textU::intSimp));
val symTest=prove(“evU P [([0],VSym x)] (ECall [1] [EVar [0];ESym y]) (VBool (x=y))”,
 irule firstArg >> qexistsl_tac [‘VSym x’,‘[VSym y]’] >>
 simp [value,lookup_def,textU,eqSym] >> irule moreArg >> simp [symEval,lastArg]);
val fnU=prove(“∀g. (g=of_string "cc.collect" ∨ g=of_string "cc.select") ⇒
 callU P (of_string "fn") [VSym g] (VPartial g [])”,
 simp [of_string_def] >> rw [] >> openU "fn" >> simp [fnBody,of_string_def] >>
 (irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ifU) symTest) >>
 simp [MATCH_MP emptyCall fnCollect] >>
 irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ifU) symTest) >>
 simp [MATCH_MP emptyCall fnSelect]));
val fnEval=prove(“∀g. (g=of_string "cc.collect" ∨ g=of_string "cc.select") ⇒
 evU P rho (ECall (of_string "fn") [ESym g]) (VPartial g [])”,
 rpt strip_tac >> irule firstArg >> qexistsl_tac [‘VSym g’,‘[]’] >> simp [fnU,lastArg,symEval]);
