(* Both counterexamples are executable programs. The second has the same
   heap allocation pattern as the real residual but returns a bad function. *)
val original = DB.fetch "-" "identity_src_def";
val shared = defineClosed "lostCapture"
  “([(0,[],Lam 0 (SOME 36) (Prim AddK
          (More (Var 36) (More (Lit (Num 7)) (Lit Nil)))));
     (1,[156],Named 0 (Lit Nil))]:functions)”;
val wrong = defineClosed "wrongBody"
  “([(0,[],Invoke (Lam 0 (SOME 57) (Lam 1 (SOME 36)
        (Prim SubK (More (Var 36) (More (Var 57) (Lit Nil))))))
        (More (Lit (Num 7)) (Lit Nil)));
     (1,[156],Named 0 (Lit Nil))]:functions)”;
val callEleven = “[(λlog:history. (32:num,
       (case SND (HD log) of OK f => f | _ => Nil),Cell (Num 11) Nil))]”;
fun refute name bad =
  let val p = lhs(concl original)
      val q = lhs(concl bad)
      val obs = “FST (interact ^p ^callEleven [] (entryK ^p 0 [Num 7;Nil] 32 initial)) =
                 FST (interact ^q ^callEleven [] (entryK ^q 1 [Nil] 32 initial))”
      val neg = EQF_ELIM ((PURE_REWRITE_CONV [original,bad] THENC EVAL) obs)
      val goal = “∀C. ¬heapAccept ^p ^q 0 1 (Num 7) C”
      val th = prove(goal,rpt strip_tac >> drule heap_client_sound >>
                disch_then (mp_tac o Q.SPECL [‘32’,‘Nil’,‘^callEleven’]) >>
                ACCEPT_TAC (NOT_ELIM neg))
      val _ = save_thm (name^"_witness",closed neg)
      val _ = save_thm (name^"_impossible",closed th)
  in print ("REFUTED "^name^"\n") end;
val _ = refute "lost_capture" shared;
val _ = refute "wrong_body" wrong;
