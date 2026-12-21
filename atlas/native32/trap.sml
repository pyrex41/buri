val trapOK=prove(
 “evU P rho a x ∧ evU P ((i,x)::rho) b v ⇒
 evU P rho (ETrap (ELet i a b) h) v”,
 simp [ev,goes] >> strip_tac >> gen_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KLet i b rho::KTrap h rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret v;kont:=KTrap h rho::k;mem:=machineU|>’ >>
 simp [] >> irule oneB >> simp [next_def,ret_move_def]);
val trapBad=prove(
 “exitU P rho a (Throw ex) ⇒
 evU P rho (ETrap (ELet i a b) (ELam j (EBool F))) (VBool F)”,
 simp [ev,goes,exitU] >> strip_tac >> gen_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Throw ex;kont:=KLet i b rho::KTrap (ELam j (EBool F)) rho::k;mem:=machineU|>’ >>
 simp [] >> NTAC 4 (irule prep >> simp [next_def,throw_move_def,eval_move_def,ret_move_def,apply_value_def,continue_with_def]) >>
 irule oneB >> simp [next_def,eval_move_def]);
val heads=prove(“∀ws. tapeU (tasks ws)”,
 Induct >> simp (shape::tasks_def::argsK_def::enc_def::short) >> gen_tac >> PairCases_on ‘h’ >>
 fs (shape::tasks_def::argsK_def::enc_def::short@[unpack5]));
val reject=prove(“specWF p ∧ ¬tapeU w ⇒ ¬sc_verify p s r d w”,
 metis_tac [raw_verify_equivalence,heads]);
