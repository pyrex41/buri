open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Pruning6Theory Checked6Theory;
val _=new_theory "Auto6";
Definition column6_def:
 column6 R l pat (a,b) ⇔
  if staticD pat then (∃v. pat = quoteD v ∧ pure5 l a v) else R a b
End
Theorem derive6:
 ∀ps xs ys. LENGTH xs = LENGTH ys ∧ LIST_REL (column6 R l) ps (ZIP (xs,ys)) ⇒
 plan6 l ps (spine5 xs) (spine5 (prune ps ys)) (prune ps (ZIP (xs,ys))) ∧
 (∀a b. MEM (a,b) (prune ps (ZIP (xs,ys))) ⇒ R a b)
Proof
 Induct >> Cases_on ‘xs’ >> Cases_on ‘ys’ >> simp [spine5_def,plan6_end6,prune_def,column6_def] >>
 rpt strip_tac >> Cases_on ‘staticD h''’ >> fs [spine5_def] >>
 metis_tac [plan6_omit,plan6_keep]
QED
Theorem link6:
 ALOOKUP p i = SOME (xs,a) ∧ ALOOKUP q j = SOME (prune ps xs,b) ∧
 LENGTH xs = LENGTH ps ∧ LENGTH args = LENGTH rest ∧
 LIST_REL (column6 (λx y. cert6 p q N l x r y) l) ps (ZIP (args,rest)) ∧
 (∀vs. LIST_REL fits6 ps vs ⇒ N (ZIP (xs,vs)) a (ZIP (prune ps xs,prune ps vs)) b) ⇒
 cert6 p q N l (Named i (spine5 args)) r (Named j (spine5 (prune ps rest)))
Proof
 strip_tac >> irule cert6_pruned >>
 qexistsl_tac [‘a’,‘b’,‘prune ps (ZIP (args,rest))’,‘ps’,‘xs’] >>
 simp [] >> drule_all derive6 >> simp []
QED
Theorem selected6:
 EVERY (ancestor (Sym i) ps) h ∧ LIST_REL holds ps vs ∧
 LIST_REL (λx p. acalls [T;T;F;T;F;T] [x] p) terms ps ∧
 ALOOKUP p i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ⇒
 ∃rs why. acalls [T;F;F;F;T;T] [Sym i;enc terms;enc h] (edgeD (Sym i) rs terms why) ∧
  restore rs (prune rs vs) = SOME vs ∧ MEM why [Sym 32;Sym 72;Sym 82] ∧
  (∀q j b N l r args render.
   ALOOKUP q j = SOME (prune rs xs,b) ∧ LENGTH args = LENGTH terms ∧
   LIST_REL (column6 (λx y. cert6 p q N l x r y) l) rs (ZIP (args,MAP render terms)) ∧
   (∀us. LIST_REL fits6 rs us ⇒ N (ZIP (xs,us)) a (ZIP (prune rs xs,prune rs us)) b) ⇒
   cert6 p q N l (Named i (spine5 args)) r (Named j (spine5 (prune rs (MAP render terms)))))
Proof
 strip_tac >> drule_all choose5 >> strip_tac >>
 qexistsl_tac [‘rs'’,‘why’] >> simp [] >> rpt strip_tac >>
 irule link6 >> simp [] >> metis_tac [LIST_REL_LENGTH]
QED
val _=export_theory();

