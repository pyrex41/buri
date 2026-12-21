open GenerateTheory;
val runtime=Define ‘machineU=installU 0 (srcJ sourceO specSelf)’;
val unlimited=Define ‘freeU P = P with stack_limit:=NONE’;
val ready=prove(“readyR (freeU P) machineU”,simp [runtime,installed,unlimited]);
val stack=prove(“(freeU P).stack_limit=NONE”,simp [unlimited]);
val call=Define ‘callU P f xs v ⇔ ∀k. ∃c.
 call_named (freeU P) f xs k machineU=MTau c ∧
 hopsB (freeU P) c <|ctl:=Ret v;kont:=k;mem:=machineU|>’;
val ev=Define ‘evU P rho e v ⇔ goesB (freeU P) machineU rho e v’;
val value=prove(“lookup i rho=SOME v ⇒ evU P rho (EVar i) v”,simp [ev,varOK]);
val tails=Define ‘argsU P rho f acc es vs ⇔ ∀k v. callU P f (REVERSE acc ++ vs) v ⇒
 ∀x xs. acc=x::xs ⇒ hopsB (freeU P)
 <|ctl:=Ret x;kont:=KCallArgs f xs es rho::k;mem:=machineU|>
 <|ctl:=Ret v;kont:=k;mem:=machineU|>’;
val lastArg=prove(“argsU P rho f acc [] []”,
 rw [tails,call] >> first_x_assum (qspec_then ‘k’ strip_assume_tac) >>
 irule prep >> fs [next_def,ret_move_def]);
val moreArg=prove(“evU P rho e y ∧ argsU P rho f (y::acc) es ys ⇒
 argsU P rho f acc (e::es) (y::ys)”,
 rw [tails,ev,goes] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret y;kont:=KCallArgs f (x::xs) es rho::k;mem:=machineU|>’ >>
 fs [] >> metis_tac [prove(“∀xs y ys. xs ++ [y] ++ ys=xs ++ y::ys”,Induct >> simp [])]);
val firstArg=prove(“evU P rho e y ∧ argsU P rho f [y] es ys ∧ callU P f (y::ys) v ⇒
 evU P rho (ECall f (e::es)) v”,
 rw [tails,ev,goes] >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret y;kont:=KCallArgs f [] es rho::k;mem:=machineU|>’ >>
 fs [] >> metis_tac [prove(“∀xs y ys. xs ++ [y] ++ ys=xs ++ y::ys”,Induct >> simp [])]);
val user=prove(“lookup f machineU.gfuns=SOME (FUser ps b) ∧ LENGTH xs=LENGTH ps ∧
 evU P (ZIP(ps,xs)) b v ⇒ callU P f xs v”,
 strip_tac >> fs [ev,goes] >> PURE_ASM_REWRITE_TAC [call,call_named_def] >>
 ‘DROP (LENGTH ps) xs=[] ∧ TAKE (LENGTH ps) xs=xs’ by metis_tac [DROP_LENGTH_NIL,TAKE_LENGTH_ID] >> simp [continue_with_def]);
