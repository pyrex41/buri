open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory;
val _ = new_theory "Literal";

Theorem spine:
  evalK p (SUC n) env (More a b) w =
  nextK (evalK p n env a w) (λx h. nextK (evalK p n env b h) (λy t. (OK (Cell x y),t)))
Proof simp [Once evalK_def]
QED
Theorem literal:
  evalK p (SUC n) env (Lit x) w = (OK x,w)
Proof simp [Once evalK_def]
QED
Theorem construct:
  evalK p (SUC n) env (Prim ConsK a) w =
    nextK (evalK p n env a w) (λxs. stepK ConsK (argsK xs))
Proof simp [Once evalK_def]
QED
Theorem literal_total:
  ∀v. ∃m. ∀n prog env w. m ≤ n ⇒
     evalK prog n env (literalK v) w = (OK v,w)
Proof
  Induct >> PURE_REWRITE_TAC [literalK_def] >>
  rpt gen_tac >> TRY (qexists_tac ‘1’ >> Cases >> simp [evalK_def] >> NO_TAC)
  >> pop_assum mp_tac >> pop_assum mp_tac >> disch_then (qx_choose_then ‘j’ assume_tac) >> disch_then (qx_choose_then ‘k’ assume_tac)
  >> qexists_tac ‘j+k+4’ >> rpt strip_tac
  >> ‘∃t. n = SUC (SUC (SUC (SUC t)))’ by (qexists_tac ‘n-4’ >> decide_tac)
  >> ‘j ≤ SUC t ∧ k ≤ SUC t ∧ j ≤ SUC (SUC t) ∧ k ≤ SUC (SUC t)’ by (fs [] >> decide_tac)
  >> ‘evalK prog (SUC (SUC t)) env (literalK v) w = (OK v,w)’ by metis_tac []
  >> ‘evalK prog (SUC t) env (literalK v') w = (OK v',w)’ by metis_tac []
  >> simp [construct,spine,literal,nextK_def,stepK_def,argsK_def]
QED
val _ = export_theory();
