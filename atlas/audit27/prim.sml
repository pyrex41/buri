val facts27= qpat_x_assum ‘(_ ∧ _) ⇒ _ ∧ _’ (fn th =>
 let val (a,b)=dest_conj(rand(rator(concl th))) in
 SUBGOAL_THEN a (fn lemma => assume_tac (DISCH b (CONJUNCT1 (MP th (CONJ lemma (ASSUME b)))))) >- ((qexists_tac ‘[a]’ >> simp [enc_def] >> NO_TAC) ORELSE (qexists_tac ‘[a;b]’ >> simp [enc_def])) >>
 ALL_TAC end);
val keep27=drule keepReach27 >> simp [] >> strip_tac >> fs [] >>
 rpt (CHANGED_TAC (fs [Once readO_def,makeO_def])) >>
 TRY (irule (REWRITE_RULE [enc_def] lowerK_pair) >> simp [] >> NO_TAC) >>
 irule lowerK_op >> simp [opformK_def,opwireK_def] >> metis_tac [];
val fork27=facts27 >> qpat_x_assum ‘acalls _ [_;_] _’ (fn th =>
 let val a=listSyntax.dest_list (rand(rator(concl th))) |> fst
 in assume_tac th >> Cases_on ‘y' = Cell ^(hd a) ^(hd(tl a))’ end);
