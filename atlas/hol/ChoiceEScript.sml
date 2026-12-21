open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;

open LocalETheory;
val _=new_theory "ChoiceE";
Definition specPrimitive_def:
 specPrimitive opn args = Prim opn args
End
Definition specDrivePrimitive_def:
 specDrivePrimitive opn args k (hist:historyE) =
 case probeE k.staticE (Prim opn args) of
   SOME v => Lit v
 | NONE => Prim opn (k.childE args)
End
Definition specLegalPrimitive_def:
 specLegalPrimitive opn args k hist ⇔ closedE k hist ∧ coversE k.staticE k.leftE ∧
 (probeE k.staticE (Prim opn args) = NONE ⇒ childOK k hist args)
End
Theorem primitive_certE:
 specLegalPrimitive opn args k hist ⇒
 certE k hist k.leftE (specPrimitive opn args) k.rightE (specDrivePrimitive opn args k hist)
Proof
 simp [specLegalPrimitive_def,specPrimitive_def,specDrivePrimitive_def,childOK_def,certE_def] >>
 Cases_on ‘probeE k.staticE (Prim opn args)’ >> simp [] >> strip_tac
 >- metis_tac [certB_prim]
 >> irule certB_computed >> qexists_tac ‘x’ >> simp [pure5_leaf,leaf_def] >>
 metis_tac [probe_pureE,pure5_leaf,leaf_def]
QED
Theorem primitive_driving_sound:
 ∀opn args k hist. specLegalPrimitive opn args k hist ⇒ specLocalSound k hist (specPrimitive opn args) (specDrivePrimitive opn args k hist)
Proof metis_tac [local_certE,primitive_certE,specLegalPrimitive_def]
QED
Definition specDriveBranch_def:
 specDriveBranch g a b k (hist:historyE) =
 if probeE k.staticE g = SOME (Sym 1) then k.childE a else
 if probeE k.staticE g = SOME (Sym 0) then k.childE b else
 IfK (k.childE g) (k.childE a) (k.childE b)
End
Definition specLegalBranch_def:
 specLegalBranch g a b k hist ⇔ closedE k hist ∧ coversE k.staticE k.leftE ∧
 (if probeE k.staticE g = SOME (Sym 1) then childOK k hist a else
  if probeE k.staticE g = SOME (Sym 0) then childOK k hist b else
  childOK k hist g ∧ childOK k hist a ∧ childOK k hist b)
End
Theorem branch_certE:
 specLegalBranch g a b k hist ⇒
 certE k hist k.leftE (IfK g a b) k.rightE (specDriveBranch g a b k hist)
Proof
 rw [specLegalBranch_def,specDriveBranch_def,childOK_def,certE_def] >>
 gvs [] >> metis_tac [probe_pureE,certB_branch,
  SIMP_RULE (srw_ss()) [] (Q.INST [‘test’|->‘T’] certB_chosen),
  SIMP_RULE (srw_ss()) [] (Q.INST [‘test’|->‘F’] certB_chosen)]
QED
Theorem branch_driving_sound:
 ∀g a b k hist. specLegalBranch g a b k hist ⇒ specLocalSound k hist (IfK g a b) (specDriveBranch g a b k hist)
Proof metis_tac [local_certE,branch_certE,specLegalBranch_def]
QED
val _=export_theory();
