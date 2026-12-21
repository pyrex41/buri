open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory UniversalTheory;
val _=new_theory "Depth";
Definition extendsK_def:
 extendsK (a:status # world) b ⇔ FST a = Timeout ∨ a = b
End
Theorem reflK[simp]:
 extendsK a a
Proof simp [extendsK_def]
QED
Theorem next_ext:
 extendsK a b ∧ (∀x h. extendsK (k x h) (l x h)) ⇒ extendsK (nextK a k) (nextK b l)
Proof PairCases_on ‘a’ >> Cases_on ‘a0’ >> simp [nextK_def,extendsK_def] >> strip_tac >> gvs [nextK_def]
QED
Theorem trap_ext:
 extendsK a b ∧ (∀x h. extendsK (k x h) (l x h)) ⇒
 extendsK (case a of (Fault x,h) => k x h | r => r)
          (case b of (Fault x,h) => l x h | r => r)
Proof PairCases_on ‘a’ >> Cases_on ‘a0’ >> simp [extendsK_def] >> strip_tac >> gvs [nextK_def]
QED
Theorem deepen:
 ∀m n env e w. m ≤ n ⇒ extendsK (evalK p m env e w) (evalK p n env e w)
Proof
 Induct >- simp [evalK_def,extendsK_def] >>
 Cases >> simp [] >> rpt gen_tac >> strip_tac >> Cases_on ‘e’ >>
 PURE_ONCE_REWRITE_TAC [evalK_def] >> simp [] >>
 rpt (FIRST [match_mp_tac next_ext,match_mp_tac trap_ext,conj_tac,gen_tac,
             CHANGED_TAC (simp []),IF_CASES_TAC,CASE_TAC]) >>
 first_assum (qspecl_then [‘n'’,‘env’,‘e'’,‘w’] (mp_tac o REWRITE_RULE [extendsK_def])) >>
 simp [] >> TRY (strip_tac >> gvs [] >> match_mp_tac next_ext >> simp []) >>
 simp [extendsK_def]
QED

Theorem go_deepen:
 m ≤ n ∧ FST (goK p i xs m w) ≠ Timeout ⇒ goK p i xs n w = goK p i xs m w
Proof
 simp [goK_def] >> rpt (CASE_TAC >> simp []) >> rw [] >>
 metis_tac [deepen,extendsK_def]
QED
Theorem completion:
 conform p ⇒
 ((∃k. FST (runD (residual p s) x k w) ≠ Timeout ∧
       obs = observeK (runD (residual p s) x k w)) ⇔
  completes (table p) 2 [s;x] w obs)
Proof
 simp [completes_def] >> strip_tac >> eq_tac >> strip_tac
 >- (‘¬(k < 4)’ by (strip_tac >> drule_all dispatch_short >> simp [] >> metis_tac [pairTheory.FST]) >>
     ‘∃n. k = SUC(SUC(SUC(SUC n)))’ by (qexists_tac ‘k-4’ >> decide_tac) >>
     gvs [exact_dispatch] >> metis_tac []) >>
 qexists_tac ‘SUC(SUC(SUC(SUC m)))’ >>
 ‘goK (table p) 2 [s;x] (SUC(SUC(SUC m))) w = goK (table p) 2 [s;x] m w’
   by (match_mp_tac go_deepen >> simp []) >>
 simp [exact_dispatch]
QED
Theorem deterministic:
 FST (goK p i xs m w) ≠ Timeout ⇒
 (completes p i xs w obs ⇔ obs = observeK (goK p i xs m w))
Proof
 rw [completes_def] >> eq_tac >> strip_tac >-
 (‘m ≤ m' ∨ m' ≤ m’ by decide_tac >> metis_tac [go_deepen]) >>
 metis_tac []
QED
val _=export_theory();


