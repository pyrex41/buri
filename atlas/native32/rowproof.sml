fun simplifyHyp th=let
 val goals=CONJUNCTS (ASSUME(fst(dest_imp(concl th))))
 fun proof h=let val t=concl h in EQT_ELIM (SIMP_CONV (srw_ss()) [] t) handle HOL_ERR _=>h end
 val simpH=map proof goals
 val keep=filter (fn t=>not(null(hyp t))) simpH
 val gs=list_mk_conj(map concl keep)
 fun cert t=if null(hyp t) then t else first (fn a=>aconv(concl a)(concl t)) (CONJUNCTS (ASSUME gs))
 in GEN_ALL (DISCH gs (MP th (LIST_CONJ(map cert simpH)))) end;
val clean=simplifyHyp rowCalc;
