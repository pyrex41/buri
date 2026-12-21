open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory;
open Pure5Theory Checked5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

val _=new_theory "Dispatch5";
Definition spine5_def:
 (spine5 [] = Lit Nil) ∧
 (spine5 (a::xs) = More a (spine5 xs))
End
Definition rows5_def:
 rows5 p q names l a r b ⇔ ∃i ps xs vs.
  ALOOKUP p i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧
  ALOOKUP q (names i ps) = SOME (prune ps xs,b) ∧
  LIST_REL holds ps vs ∧ l = ZIP (xs,vs) ∧ r = ZIP (prune ps xs,prune ps vs)
End
Theorem unpack5:
 ∀xs. argsK (enc xs) = xs
Proof Induct >> simp [argsK_def,enc_def]
QED
Theorem spine_ready:
 ∀xs vs. LIST_REL (pure5 l) xs vs ⇒ pure5 l (spine5 xs) (enc vs)
Proof
 Induct >> Cases_on ‘vs’ >> simp [spine5_def,enc_def] >>
 metis_tac [pure5_pair,pure5_leaf,leaf_def]
QED
Theorem drop_columns:
 ∀ps xs vs. LIST_REL R xs vs ⇒ LIST_REL R (prune ps xs) (prune ps vs)
Proof
 Induct >> Cases_on ‘xs’ >> Cases_on ‘vs’ >> simp [prune_def] >> rw [] >> simp []
QED
Theorem same_width:
 ∀ps xs vs. LENGTH xs = LENGTH vs ⇒ LENGTH (prune ps xs) = LENGTH (prune ps vs)
Proof Induct >> Cases_on ‘xs’ >> Cases_on ‘vs’ >> simp [prune_def] >> rw [] >> simp []
QED
Theorem link_selected:
 ALOOKUP p i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧
 ALOOKUP q (names i ps) = SOME (prune ps xs,b) ∧
 LIST_REL holds ps vs ∧ LIST_REL (pure5 l) args vs ∧ LIST_REL (pure5 r) rest vs ⇒
 cert5 p q (rows5 p q names) l (Named i (spine5 args)) r
     (Named (names i ps) (spine5 (prune ps rest)))
Proof
 strip_tac >> irule cert5_special >> qexistsl_tac [‘a’,‘b’,‘enc (prune ps vs)’,‘enc vs’,‘xs’,‘prune ps xs’] >>
 simp [unpack5] >> rpt conj_tac >>
 TRY (irule spine_ready >> metis_tac [drop_columns] >> NO_TAC) >>
 TRY (irule same_width >> metis_tac [LIST_REL_LENGTH] >> NO_TAC) >>
 TRY (irule LIST_REL_LENGTH >> metis_tac [] >> NO_TAC) >>
 simp [rows5_def] >> qexistsl_tac [‘i’,‘ps’,‘xs’,‘vs’] >> simp []
QED
Theorem actual_dispatch:
 EVERY (ancestor (Sym i) ps) h ∧ LIST_REL holds ps vs ∧
 LIST_REL (λx p. acalls [T;T;F;T;F;T] [x] p) terms ps ∧
 LIST_REL (pure5 l) args vs ∧ LIST_REL (pure5 r) (MAP render terms) vs ∧
 ALOOKUP p i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ⇒
 ∃rs why. acalls [T;F;F;F;T;T] [Sym i;enc terms;enc h] (edgeD (Sym i) rs terms why) ∧
  restore rs (prune rs vs) = SOME vs ∧ MEM why [Sym 32;Sym 72;Sym 82] ∧
  (∀q names b. ALOOKUP q (names i rs) = SOME (prune rs xs,b) ⇒
    cert5 p q (rows5 p q names) l (Named i (spine5 args)) r
      (Named (names i rs) (spine5 (prune rs (MAP render terms)))))
Proof
 strip_tac >> drule_all choose5 >> strip_tac >>
 qexistsl_tac [‘rs'’,‘why’] >> simp [] >> rpt strip_tac >>
 irule link_selected >> metis_tac [LIST_REL_LENGTH]
QED
val _=export_theory();


