fun spec t=flat(ASSUME t);
fun goal th=let val t=concl th in if is_imp t then #2(dest_imp t) else t end;
fun align spec result=let val eq=mk_eq(rand(goal result),rand(concl spec))
 val th=if is_imp (concl result) then UNDISCH result else result
 val t=EQ_MP (AP_TERM (rator(concl th)) (ASSUME eq)) th
 in GEN_ALL (closeHyp t) end;
val patU=prove(“∀x. callU P (of_string "cc.pattern") [wireU x] (VBool (sc_pattern x))”,
 simp [of_string_def] >> ho_match_mp_tac sc_pattern_ind >>
 rpt conj_tac >> rpt gen_tac >> TRY strip_tac >> irule (align patSpec patCalc) >>
 simp (sc_pattern_def::short) >> rw [] >> gvs []);
fun recursiveU t ind def deps=let val s=spec t
 val (_,[_ ,f,xs,_])=strip_comb(concl s)
 val name= #1(valOf(List.find(fn(n,_)=>aconv f (idU n)) links))
 val step=align s (computed name xs (s::map flat deps))
 val vs=map rand (#1(listSyntax.dest_list xs))
 val _=print ("Inducting "^name^"\n")
 in prove(list_mk_forall(vs,t),
 simp [of_string_def] >> ho_match_mp_tac ind >>
 rpt conj_tac >> rpt gen_tac >> TRY strip_tac >> irule step >>
 simp (def::short) >> rw [] >> gvs []) end;
val patsU=recursiveU “callU P (of_string "cc.pats") [wireU a;wireU b] (VBool (sc_pats a b))” sc_pats_ind sc_pats_def [patU];
val keyU=recursiveU “callU P (of_string "cc.key") [wireU a;wireU b] (VBool (sc_key a b))” sc_key_ind sc_key_def [patsU];
val histU=recursiveU “callU P (of_string "cc.history") [wireU a;wireU b] (VBool (sc_history a b))” sc_history_ind sc_history_def [keyU];
