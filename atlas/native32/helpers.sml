val lengthSpec=spec “callU P (of_string "length") [wireU a] (VNum (NInt (&(LENGTH (argsK a)))))”;
val lenU=prove(“∀a. callU P (of_string "length") [wireU a] (VNum (NInt (&(LENGTH (argsK a)))))”,
 simp [of_string_def] >> Induct >> rpt strip_tac >> openU "length" >>
 PURE_REWRITE_TAC [lenBody] >> decideU slots >> simp [argsK_def] >>
 TRY (simp [ev,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def] >> NO_TAC) >>
 proveEv (lengthSpec::slots) >> simp short);
val coverU=recursiveU “callU P (of_string "cc.cover") [wireU a;wireU b] (VBool (sc_cover a b))” sc_cover_ind sc_cover_def [memU];
val distSpec=spec “callU P (of_string "cc.distinct") [wireU a] (VBool (sc_distinct a))”;
fun condTac rules (asl,w)=let val (_, [p,rho,e,v])=strip_comb w
 val (ab,rest)=listSyntax.dest_cons(rand e)
 val (a,b)=pairSyntax.dest_pair ab
 val x=derive rules rho a
 val t=MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] condU) x
 in (MATCH_MP_TAC (closeHyp (UNDISCH (UNDISCH (substU t [("b",b),("rest",rest),("v",v)])))) >> simp short) (asl,w) end;
val distinctU=prove(“∀xs. callU P (of_string "cc.distinct") [wireU (enc xs)] (VBool (sc_distinct (enc xs)))”,
 simp [of_string_def] >> Induct >> rpt strip_tac >> openU "cc.distinct" >>
 simp [enc_def] >> condTac [] >> TRY(condTac []) >>
 proveEv [distSpec,flat memU] >> simp (sc_distinct_def::short));
