val packed=prove(“evU P [([0],wireU a);([1],wireU b);([2],wireU c)]
 (ECall [0] [EVar [0];ECall [0] [EVar [1];ECall [0] [EVar [2];ENil]]]) (wireU (enc [a;b;c]))”,
 proveEv slots >> simp [wire,enc_def]);
val appU=Define ‘appU g a b c=EApp (EApp (EApp (ECall (of_string "fn") [ESym g]) [a]) [b]) [c]’;
val bridge=prove(
 “(g=of_string "cc.collect" ∨ g=of_string "cc.select") ∧
 lookup g machineU.gfuns=SOME (FUser [[0];[1];[2]] (packU f)) ∧
 normal n (srcJ sourceO specSelf) f 3 fnc ∧ fnc [x;y;z] unused=Specialize$ret v ∧
 evU P rho a (wireU x) ∧ evU P rho b (wireU y) ∧ evU P rho c (wireU z) ⇒
 evU P rho (appU g a b c) (wireU v)”,
 disch_tac >> ‘evU P rho (ECall (of_string "fn") [ESym g]) (VPartial g [])’ by metis_tac [fnEval] >>
 fs [ev,appU] >> irule curried_call >> simp [stack] >>
 qexistsl_tac [‘packU f’,‘g’,‘[0]’,‘[1]’,‘[2]’,‘wireU x’,‘wireU y’,‘wireU z’] >>
 simp [] >> (conj_tac >- metis_tac []) >> PURE_REWRITE_TAC [pack,runtime] >> irule entryR >> simp [stack,allSafe] >>
 qexistsl_tac [‘fnc’,‘n’,‘[x;y;z]’] >> simp [REWRITE_RULE [ev,runtime] packed]);
val selectU=prove(
 “acalls [F;F;F;T;T;F] [p;k;h] v ∧ evU P rho a (wireU p) ∧ evU P rho b (wireU k) ∧ evU P rho c (wireU h) ⇒
 evU P rho (appU (of_string "cc.select") a b c) (wireU v)”,
 simp [acalls_def,yields_def] >> strip_tac >>
 qpat_x_assum ‘∀n. _’ (qspec_then ‘b'’ mp_tac) >> simp [] >> strip_tac >>
 irule bridge >> simp [of_string_def,fnSelect] >>
 qexistsl_tac [‘22’,‘Specialize$run onlineV3 b' [F;F;F;T;T;F]’,‘b'’,‘p’,‘k’,‘h’] >> simp [selectN]);
val collectU=prove(
 “sc_edges y v ⇒ callU P (of_string "cc.edges") [wireU y] (wireU v)”,
 simp [sc_edges_def,acalls_def,yields_def,of_string_def] >> strip_tac >>
 qpat_x_assum ‘∀n. _’ (qspec_then ‘b’ mp_tac) >> simp [] >> strip_tac >>
 openU "cc.edges" >> irule (SIMP_RULE (srw_ss()) [appU,of_string_def] (Q.INST [‘g’|->‘of_string "cc.collect"’] bridge)) >>
 simp [fnCollect] >> qexistsl_tac [‘28’,‘Specialize$run onlineV3 b [F;F;T;F;F]’,‘b’,‘y’,‘Nil’,‘Nil’] >>
 simp [collectN,nilU,value,lookup_def,textU]);
