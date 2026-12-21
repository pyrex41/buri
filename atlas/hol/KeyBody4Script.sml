open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open rich_listTheory GuardedTheory AutoEscapeTheory BodyTheory;

open Fundamental4Theory ActiveKeysTheory ActiveSearchTheory RawTheory CoreReadTheory ReconstructTheory;
val _=new_theory "KeyBody4";
Definition facts4_def:
 (facts4 [] ps (x:num) = (NONE:datum option)) ∧
 (facts4 (i::is) [] x = NONE) ∧
 (facts4 (i::is) (p::ps) x =
    if x = i then (if staticD p then SOME (leftD (rightD p)) else NONE)
    else facts4 is ps x)
End
Theorem dynamic_only:
 ∀a s x. MEM x (used (gen4 s a)) ⇒ s x = NONE
Proof
 Induct >> simp [gen4_def,used_def,MEM_FILTER,wrap_used,pick4_def] >>
 rpt gen_tac >> REPEAT CASE_TAC >> simp [used_def] >>
 rpt strip_tac >> res_tac >> gvs [mask4_def] >> metis_tac []
QED
Theorem unfold_literal:
 holds p v ∧ staticD p ⇒ leftD (rightD p) = v
Proof
 rw [Once holds_cases] >> gvs [staticD_def,quoteD_def,leftD_def,rightD_def]
QED
Theorem slots_zip:
 ∀xs ps vs. LENGTH xs = LENGTH ps ∧ LIST_REL holds ps vs ⇒
 ∀x. MEM x xs ⇒ ∃v. ALOOKUP (ZIP (xs,vs)) x = SOME v ∧
  ((facts4 xs ps x = NONE ∧ ALOOKUP (ZIP (prune ps xs,prune ps vs)) x = SOME v) ∨
    facts4 xs ps x = SOME v)
Proof
 Induct >> Cases_on ‘ps’ >> Cases_on ‘vs’ >> simp [] >>
 rpt gen_tac >> strip_tac >> gen_tac >>
 Cases_on ‘x=h''’ >> Cases_on ‘staticD h’ >> simp [facts4_def,prune_def,ALOOKUP_def] >> metis_tac [unfold_literal]
QED
Theorem key_binding:
 LENGTH xs = LENGTH ps ∧ LIST_REL holds ps vs ∧ (∀x. MEM x (used a) ⇒ MEM x xs) ⇒
 expect4 (facts4 xs ps) (ZIP (xs,vs)) a ∧
 live4 (ZIP (xs,vs)) (ZIP (prune ps xs,prune ps vs)) (gen4 (facts4 xs ps) a)
Proof
 simp [expect4_def,live4_def] >> rpt strip_tac >>
 metis_tac [slots_zip,dynamic_only,no_new4,optionTheory.NOT_NONE_SOME]
QED
Theorem every_body:
 valid4 p ∧ LENGTH xs = LENGTH ps ∧ (∀x. MEM x (used a) ⇒ MEM x xs) ∧
 restore ps ds = SOME vs ⇒
 ∀ks out. replay p (λk. evalK p k (ZIP (xs,vs)) a initial) ks out ⇔
 replay (program4 p)
  (λk. evalK (program4 p) k (ZIP (prune ps xs,ds)) (gen4 (facts4 xs ps) a) initial) ks out
Proof
 simp [restore_exact] >> strip_tac >> irule fundamental4 >>
 metis_tac [initial_related,key_binding]
QED
val _=export_theory();


