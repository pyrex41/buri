val condBool=prove(“evU P rho a (VBool x) ∧ (x ⇒ evU P rho b (VBool y)) ∧ (¬x ⇒ evU P rho (ECond rest) (VBool z)) ⇒
 evU P rho (ECond ((a,b)::rest)) (VBool (if x then y else z))”,
 Cases_on ‘x’ >> simp [] >> metis_tac [condU]);
val finalBool=prove(“evU P rho b v ⇒ evU P rho (ECond [(EBool T,b)]) v”,metis_tac [condU,yesU]);
fun branch derive rules rho tm=let val cs=rand tm
 fun gen ls=let val (ab,rest)=listSyntax.dest_cons ls
 val (a,b)=pairSyntax.dest_pair ab
 val y=derive rules rho b
 in if listSyntax.is_nil rest then MATCH_MP finalBool y else
 let val x=derive rules rho a and z=gen rest
 val g=rand(rand(concl x))
 in MATCH_MP condBool (CONJ x (CONJ (whenU g y) (whenU (mk_neg g) z))) end end
 in gen cs end;
fun bodyU name xs = let val th=substU (functionU name) [("xs",xs)]
 in REWRITE_RULE [LENGTH,ZIP] th end;
fun closeHyp th=if null(hyp th) then th else let val g=list_mk_conj(hyp th)
 in DISCH g (foldl(fn(t,u)=>PROVE_HYP t u) th (CONJUNCTS (ASSUME g))) end;
fun computeWith derive name xs rules=let val rule=bodyU name xs
 val (_, [p,rho,e,v])=strip_comb(fst(dest_imp(concl rule)))
 val th=branch derive rules rho e
 in closeHyp(MATCH_MP rule th) end;
fun computed name=computeWith derive name;
val short=[DB.fetch "-" "pairU_def",hdU,tlU,of_string_def];
val patSpec=flat (ASSUME “callU P (of_string "cc.pattern") [wireU x] (VBool (sc_pattern x))”);
val patCalc=computed "cc.pattern" “[wireU x]” [patSpec];
