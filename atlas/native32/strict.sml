val shape=Define ‘(tapeU Nil=T) ∧
 (tapeU (Cell x xs) ⇔ pairU x ∧ tapeU xs) ∧ (tapeU _=F)’;
val badArg=prove(“evU P rho a u ∧ exitU P rho b badHdU ⇒
 exitU P rho (EApp a [b]) badHdU”,
 simp [ev,goes,exitU,badHd] >> strip_tac >> gen_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret u;kont:=KHead [b] rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Throw (XPrim PHd);kont:=KArgs u [] [] rho::k;mem:=machineU|>’ >>
 simp [] >> irule oneB >> simp [next_def,throw_move_def]);
val spine=prove(“∀w. ¬pairU w ⇒
 exitU P [([0],f);([1],wireU w)] (ECall [2] [EVar [1]]) badHdU”,
 gen_tac >> simp [exitU] >> strip_tac >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule prep >> simp [next_def,eval_move_def,lookup_def,textU] >>
 irule oneB >> Cases_on ‘w’ >> fs (next_def::ret_move_def::badHd::dom_def::short@intSimp));
val badSpine=prove(“¬pairU w ⇒
 exitU P [([0],f);([1],wireU w)] (ECall [0] [EApp (EVar [0]) [ECall [2] [EVar [1]]];b]) badHdU”,
 strip_tac >> irule (Q.INST [‘x’|->‘VNil’] consFail) >> disj1_tac >>
 irule badArg >> simp [spine] >> qexists_tac ‘f’ >> simp [value,lookup_def,textU]);
