open EscapeTestsTheory FlexRowsTheory DialogTheory AutoEscapeTheory DirectCertTheory;
fun fixture name dest src dst =
 let val p=defineClosed (name^"P") (“[(0,[113;36],^src)]:functions”)
     val q=defineClosed (name^"Q") (“[(0,[36],^dst)]:functions”)
     val s=contents("fixtures/"^name^".core")
     val d=contents("fixtures/"^name^".kl")
     val tag=stringSyntax.fromMLstring dest
     val vs=“[(113,"s");(36,"x");(162,"y");(60,"z")]:names”
     val left=lhs(concl p) and right=lhs(concl q)
     val files=“canonical F [(0,"main")] ^vs ^left 0 "main" ^s ∧
                canonical T [(0,^tag)] ^vs ^right 0 ^tag ^d”
     val _=save_thm(name^"_bytes",closed (EQT_ELIM((PURE_REWRITE_CONV [p,q] THENC EVAL) files)))
 in (left,right,p,q) end;
val (oldP,oldQ,opdef,oqdef)=fixture "before" "timed.dst"
 “SeqK (Invoke (Lam 0 (SOME 60) (Var 113)) (More (Var 36) (Lit Nil)))
    (Invoke (Lam 1 (SOME 36) (Lam 2 (SOME 162) (Var 36))) (More (Var 36) (Lit Nil)))”
 “SeqK (Invoke (Lam 0 (SOME 60) (Lit (Num 7))) (More (Var 36) (Lit Nil)))
    (Invoke (Lam 1 (SOME 36) (Lam 2 (SOME 162) (Var 36))) (More (Var 36) (Lit Nil)))”;
val (newP,newQ,pdef,qdef)=fixture "retime" "timed.dst"
 “SeqK (Invoke (Invoke (Lam 0 (SOME 113) (Lam 1 (SOME 60) (Var 113)))
      (More (Var 113) (Lit Nil))) (More (Var 36) (Lit Nil)))
    (Invoke (Lam 2 (SOME 36) (Lam 3 (SOME 162) (Var 36))) (More (Var 36) (Lit Nil)))”
 “SeqK (Invoke (Invoke (Lam 0 (SOME 113) (Lam 1 (SOME 60) (Var 113)))
      (More (Lit (Num 7)) (Lit Nil))) (More (Var 36) (Lit Nil)))
    (Invoke (Lam 2 (SOME 36) (Lam 3 (SOME 162) (Var 36))) (More (Var 36) (Lit Nil)))”;
val _=save_thm("allocation_regression",closed (EQT_ELIM ((PURE_REWRITE_CONV [opdef,oqdef,pdef,qdef] THENC EVAL)
 “FST (entryK ^oldP 0 [Num 7;Nil] 12 initial) = OK (Proc 3) ∧
  FST (entryK ^oldQ 0 [Nil] 12 initial) = OK (Proc 1) ∧
  FST (entryK ^newP 0 [Num 7;Nil] 12 initial) = OK (Proc 3) ∧
  FST (entryK ^newQ 0 [Nil] 12 initial) = OK (Proc 3)”)));
val _=fixture "renumber" "renumber.dst" “twoD” “surviving 0”;
val _=fixture "depth" "depth.dst" “delayedD” “erase delayedD”;

(* No summaries, lambda pairing or equality premise from the exporter. *)
fun solveBody g =
 (FIRST (map irule [flex_lambda,flex_thunk,flex_pair,flex_seq,flex_invoke,
          flex_prim,flex_localK,flex_value]) >>
  simp [leaf_def,used_def,captures_def] >>
  rpt (conj_tac ORELSE gen_tac ORELSE disch_tac) >> solveBody) g;
val noEdges = “λ(l:envK) (a:expr) (r:envK) (b:expr). F”;
val newCert = prove(
 “∀x. flex ^newP ^newQ ^noEdges [(113,Num 7);(36,x)]
   (SND (SND (HD ^newP))) [(36,x)] (SND (SND (HD ^newQ)))”,
 simp [pdef,qdef] >> gen_tac >> solveBody);
val _=save_thm("pin_certificate",closed newCert);
val pinnedClients = prove(
 “∀v ks out. replay ^newP (λn. entryK ^newP 0 [Num 7;v] n initial) ks out ⇔
             replay ^newQ (λn. entryK ^newQ 0 [v] n initial) ks out”,
 rpt gen_tac >>
 mp_tac (MATCH_MP (GEN_ALL retimed_clients)
    (LIST_CONJ [prove(“complete ^newP ^newQ ^noEdges”,simp [complete_def]),
       SPEC “v:datum” newCert,Q.INST [‘C’|->‘flex ^newP ^newQ ^noEdges’] initial_related])) >>
 simp [entryK_def,pdef,qdef]);
val _=save_thm("pin_clients",closed pinnedClients);
