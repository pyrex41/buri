val andU=prove(“evU P rho a (VBool x) ∧ (x ⇒ evU P rho b (VBool y)) ⇒ evU P rho (EAnd a b) (VBool (x ∧ y))”,
 rw [ev,goes] >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool x);kont:=KAnd b rho::k;mem:=machineU|>’ >> simp [] >>
 irule prep >> Cases_on ‘x’ >> fs [next_def,ret_move_def,push_def,stack,noStep] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool y);kont:=KAndR::k;mem:=machineU|>’ >>
 simp [] >> irule oneB >> simp [next_def,ret_move_def]);
val orU=prove(“evU P rho a (VBool x) ∧ (¬x ⇒ evU P rho b (VBool y)) ⇒ evU P rho (EOr a b) (VBool (x ∨ y))”,
 rw [ev,goes] >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool x);kont:=KOr b rho::k;mem:=machineU|>’ >> simp [] >>
 irule prep >> Cases_on ‘x’ >> fs [next_def,ret_move_def,push_def,stack,noStep] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool y);kont:=KOrR::k;mem:=machineU|>’ >>
 simp [] >> irule oneB >> simp [next_def,ret_move_def]);
val condU=prove(“evU P rho a (VBool x) ∧ (x ⇒ evU P rho b v) ∧ (¬x ⇒ evU P rho (ECond rest) v) ⇒
 evU P rho (ECond ((a,b)::rest)) v”,
 rw [ev,goes] >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool x);kont:=KCond b rest rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> Cases_on ‘x’ >> fs [next_def,ret_move_def]);
val ifU=prove(“evU P rho a (VBool x) ∧ (x ⇒ evU P rho b v) ∧ (¬x ⇒ evU P rho c v) ⇒
 evU P rho (EIf a b c) v”,
 simp [ev] >> Cases_on ‘x’ >> simp [] >> metis_tac [ready,choose]);
val yesU=prove(“evU P rho (EBool x) (VBool x)”,simp [ev,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val nilU=prove(“evU P rho ENil (wireU Nil)”,simp [ev,wire,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val symU=prove(“evU P rho (ESym (symU i)) (wireU (Sym i))”,simp [ev,wire,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
