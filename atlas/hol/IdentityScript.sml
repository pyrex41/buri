open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory DepthTheory SharingTheory;
val _=new_theory "Identity";
Theorem lit_prefix:
 evalK p (SUC (SUC m)) env (SeqK (Lit x) e) w =
 evalK p (SUC m) env e w
Proof simp [Once evalK_def] >> simp [Once evalK_def,nextK_def]
QED
Theorem emitted_fence:
 ∀k n. evalK p (k + SUC n) env (emitK (fence k e)) w =
 evalK p (SUC n) env (emitK e) w
Proof
 Induct >> simp [fence_def,emitK_def,literalK_def,ADD_CLAUSES,lit_prefix] >>
 fs [ADD_CLAUSES]
QED
Theorem key_independent:
 ALOOKUP p f = SOME ([],emitK (fence k (Lam site arg b))) ∧
 used (Lam site arg (emitK b)) = [] ⇒
 ∀env w n. evalK p (SUC (k + SUC n)) env (Named f (Lit Nil)) w =
   (OK (Proc (2*site)),w with heap := (2*site,(arg,emitK b,[]))::w.heap)
Proof
 strip_tac >> rpt gen_tac >>
 ‘evalK p (SUC (k + SUC n)) env (Named f (Lit Nil)) w =
  evalK p (k + SUC n) [] (emitK (fence k (Lam site arg b))) w’
 by (PURE_REWRITE_TAC [ADD_CLAUSES] >> irule call_nil >> simp []) >>
 simp [emitted_fence,emitK_def,evalK_def,closeK_def,world_component_equality]
QED
Theorem anchor_fresh:
 x ≠ v ⇒
 FST (closeK i (SOME x) (SeqK (Var v) b) ((v,a)::env) w) =
 OK (Proc (2*w.supply+1))
Proof simp [closeK_def,used_def,MEM_FILTER]
QED
Theorem anchor_eval:
 evalK p (SUC (SUC n)) env (SeqK (Var v) b) w = evalK p (SUC n) env b w
Proof simp [Once evalK_def] >> simp [Once evalK_def] >> CASE_TAC >> simp [nextK_def]
QED
val _=export_theory();

