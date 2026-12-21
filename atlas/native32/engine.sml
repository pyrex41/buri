fun substU th pairs=INST (map (fn (x,t)=>mk_var(x,type_of t) |-> t) pairs) th;
fun openU name=let val th=functionU name in
 fn (asl,w)=>let val xs=rand(rator w)
 val rule=REWRITE_RULE [LENGTH,ZIP] (substU th [("xs",xs)])
 in MATCH_MP_TAC rule (asl,w) end end;
val notU=prove(“callU P (of_string "not") [VBool x] (VBool (¬x))”,
 simp [of_string_def] >> openU "not" >> irule ifU >>
 qexists_tac ‘x’ >> Cases_on ‘x’ >> simp [value,lookup_def,textU,yesU]);
fun flat th=SIMP_RULE (srw_ss()) [of_string_def] th;
fun instU pat t th=let val (s,ty)=match_term pat t in INST s (INST_TYPE ty th) end;
fun callBy f xs th=let val t=SPEC_ALL th
 val a=if is_imp(concl t) then UNDISCH t else t
 in instU (rator(concl a)) “callU P ^f ^xs” a end;
fun liftCall f args res=let
 val rho=rand(rator(rator(concl(hd args))))
 val p=rand(rator(rator(rator(concl(hd args)))))
 fun tailsU acc []=substU lastArg [("acc",acc),("rho",rho),("P",p),("f",f)]
 | tailsU acc (a::xs)=MATCH_MP moreArg (CONJ a (tailsU (listSyntax.mk_cons(rand(concl a),acc)) xs))
 in MATCH_MP firstArg (CONJ (hd args) (CONJ (tailsU (listSyntax.mk_list([rand(concl(hd args))],“:value”)) (tl args)) res)) end;
fun whenU g th=DISCH g (foldl (fn (h,t)=>PROVE_HYP (MP (ASSUME(mk_imp(g,h))) (ASSUME g)) t) th (hyp th));
val symL=map (fn i=>CONV_RULE (LAND_CONV (RAND_CONV EVAL)) (substU symU [("i",numSyntax.term_of_int i)])) [2,8,9,86];
val basicCalls=map flat [consU,equalU,pairTest,hdCall,tlCall,lessU,notU];
fun lookupV rho x=let
 val th=SIMP_CONV (srw_ss()) [lookup_def,textU] “lookup ^x ^rho”
 in MATCH_MP value th end;
fun vlist xs=listSyntax.mk_list(xs,“:value”);
fun headExpr e=fst(listSyntax.dest_cons e);
fun deriveWith selectRule rules rho tm=let
 fun here th=substU th [("rho",rho)]
 fun loop e=case (fst(dest_const (fst(strip_comb e))),snd(strip_comb e)) of
 ("EVar",[x])=>lookupV rho x
 | ("EBool",[b])=>substU (here yesU) [("x",b)]
 | ("ESym",[a])=>here (valOf(List.find(fn t=>aconv (rand(rator(concl t))) e) symL))
 | ("ENil",_)=>here nilU
 | ("ENum",[x])=>prove(“evU P ^rho ^e (VNum ^x)”,simp [ev,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def])
 | ("ECall",[f,es])=>let val args=map loop (#1(listSyntax.dest_list es))
 val xs=vlist(map (rand o concl) args)
 val r=tryfind (callBy f xs) (basicCalls@rules)
     handle HOL_ERR _=>(print_term “callU P ^f ^xs”;raise Fail "no rule")
 in liftCall f args r end
 | ("EApp",[h,cs])=>let val b=rand h in selectRule (map loop [headExpr(rand(rand(rator h))),headExpr b,headExpr cs]) end
 | ("EAnd",[a,b])=>let val x=loop a in MATCH_MP andU (CONJ x (whenU (rand(rand(concl x))) (loop b))) end
 | ("EOr",[a,b])=>let val x=loop a in MATCH_MP orU (CONJ x (whenU (mk_neg(rand(rand(concl x)))) (loop b))) end
 | _=>(print_term e;raise Fail "expression")
 in loop tm end;
fun derive rules=deriveWith (fn _=>raise Fail "unexpected application") rules;
