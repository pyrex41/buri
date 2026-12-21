open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open LinkTheory RawTheory EquivarianceTheory EscapingTheory RetimingTheory FlexRowsTheory DialogTheory AutoEscapeTheory DirectCertTheory ProducingTheory IssuedTheory;
val _=new_theory "Protected";
Definition protect_def:
 protect x = Invoke
   (Lam 0 (SOME 113) (Lam 1 (SOME 60)
    (Invoke (Lam 2 (SOME 113) (Lam 3 (SOME 36) (Var 113)))
            (More (Var 113) (Lit Nil)))))
   (More x (Lit Nil))
End
Theorem protected_alias:
 (let (s,w) = evalK [] 12 [(36,Nil)] (protect (Quoted (Sym 1))) initial;
      (a,t) = evalK [] 12 [] (Enter (Proc 1) (Cell Nil Nil)) w in
     (s,a,FST (evalK [] 12 [] (Enter (Proc 1) (Cell Nil Nil)) t))) =
 (OK (Proc 1),OK (Proc 3),OK (Proc 5))
Proof EVAL_TAC
QED
Theorem protect_cert:
 flex p q N [(113,s);(36,x)] (protect (Var 113)) [(36,x)] (protect (Quoted s))
Proof
 simp [protect_def] >>
 REPEAT (FIRST [irule flex_invoke,irule flex_pair,
      (irule flex_lambda >> simp [captures_def,used_def] >> gen_tac),
      (irule flex_value >> simp [leaf_def,captures_def,used_def,ALOOKUP_def] >> NO_TAC),conj_tac])
QED
Theorem protected_escape:
 faithful f ∧ LIST_REL (respects f) ks js ⇒
 (replay (rprog f q)
   (λn. evalK (rprog f q) n (renv f [(36,x)]) (re f (protect (Quoted s))) (rwld f initial))
   js out ⇔
  ∃xs. replay p (λn. evalK p n [(113,s);(36,x)] (protect (Var 113)) initial) ks xs ∧
    out = logR f xs)
Proof
 strip_tac >> irule escaping_sound >> simp [] >> qexists_tac ‘λl a r b. F’ >>
 simp [complete_def,protect_cert,initial_related]
QED
Theorem generated_escape:
 fragment [36] a ∧ faithful f ∧ LIST_REL (respects f) ks js ⇒
 (∀g. wcalls [F;F;F;F;F] [enc (inputD a);Sym 1] g ⇔ g = issued a) ∧
 (replay (rprog f (decodeK (afterD a)))
    (λn. evalK (rprog f (decodeK (afterD a))) n (renv f [(36,v)]) (re f (erase a)) (rwld f initial))
    js out ⇔
  ∃xs. replay (beforeD a) (λn. evalK (beforeD a) n [(113,Sym 1);(36,v)] a initial) ks xs ∧
        out = logR f xs)
Proof
 strip_tac >> conj_tac >- metis_tac [main_by_construction,w_unique_call] >>
 irule escaping_sound >> simp [] >> qexists_tac ‘λl a r b. F’ >>
 simp [complete_def,driver_certificate,initial_related]
QED
val _=export_theory();


