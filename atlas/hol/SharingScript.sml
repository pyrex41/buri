open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory DepthTheory;
val _=new_theory "Sharing";
Definition fence_def:
 (fence 0 e = e) ∧
 (fence (SUC k) e = SeqK (Quoted (Num 0)) (fence k e))
End
Theorem prefix:
 evalK p (SUC (SUC m)) env (SeqK (Quoted x) e) w =
 evalK p (SUC m) env e w
Proof simp [Once evalK_def] >> simp [Once evalK_def,nextK_def]
QED
Theorem fence_eval:
 ∀k n. evalK p (k + SUC n) env (fence k e) w = evalK p (SUC n) env e w
Proof Induct >> simp [fence_def,ADD_CLAUSES,prefix] >> fs [ADD_CLAUSES]
QED
Theorem call_nil:
 ALOOKUP p f = SOME ([],b) ⇒
 evalK p (SUC (SUC n)) env (Named f (Lit Nil)) w = evalK p (SUC n) [] b w
Proof simp [Once evalK_def] >> simp [Once evalK_def,nextK_def,argsK_def]
QED
Theorem helper_shared:
 ALOOKUP p f = SOME ([],fence k (Lam site arg body)) ∧
 used (Lam site arg body) = [] ⇒
 evalK p (SUC (k + SUC n)) env (Named f (Lit Nil)) w =
 evalK p (SUC m) env' (Lam site arg body) w
Proof
 strip_tac >>
 ‘evalK p (SUC (k + SUC n)) env (Named f (Lit Nil)) w =
  evalK p (k + SUC n) [] (fence k (Lam site arg body)) w’
 by (PURE_REWRITE_TAC [ADD_CLAUSES] >> irule call_nil >> simp []) >>
 simp [fence_eval] >> simp [evalK_def,closeK_def]
QED
val _=export_theory();
