val _=Globals.linewidth:=120;
val plan27=audit27 >> shape27 >> changed27 >> TRY fold27;
val _=set_goal([],target);
val _=e plan27;
val leaves=top_goals();
fun formula (asl,w)=let val t=list_mk_imp(rev asl,w) in list_mk_forall(free_vars t,t) end;
val cuts=map formula leaves;
val _=if length cuts=13 andalso List.all (null o free_vars) cuts then () else raise Fail "unexpected frontier";
fun replay th (asl,w)=let val facts=map ASSUME (rev asl)
 val pf=foldl (fn(a,t)=>MP t a) (SPEC_ALL th) facts
 in ACCEPT_TAC pf (asl,w) end;
val checked=prove(mk_imp(list_mk_conj cuts,target),
 DISCH_THEN (fn full=>plan27 >| map replay (CONJUNCTS full)));
val _=if (Tag.isDisk(Thm.tag checked) orelse Tag.isEmpty(Thm.tag checked)) andalso null(hyp checked) andalso aconv (rand(concl checked)) target then () else raise Fail "bad reduction";
val out27=TextIO.openOut "frontier27.txt";
fun write27 s=TextIO.output(out27,s^"\n");
val _=app (fn (asl,w)=>(write27 "BEGIN";app (fn a=>write27 ("PRE "^term_to_string a)) (rev asl);write27 ("GOAL "^term_to_string w);write27 "END")) leaves;
val _=TextIO.closeOut out27;
val _=print "PASS #27 conditional reduction; 13 open goals; no theorem of unconditional alignment\n";
val serial27=TextIO.openOut "conditional27.txt";
val _=TextIO.output(serial27,term_to_string (concl checked)^"\n");
val _=TextIO.closeOut serial27;
