open HolKernel Parse boolLib bossLib listTheory arithmeticTheory
     SpecializeTheory MachineTheory LinkTheory PipelineTheory;
val _=new_theory "Integrity";

Theorem table_integrity:
 ∀tab book i ds rows. rowsD tab book i ds rows ⇒
   ALL_DISTINCT (MAP FST book) ∧
   (∀k. MEM k (MAP FST book) ⇒ ∃j. i ≤ j ∧ resolves tab k j)
Proof
 gen_tac >> ho_match_mp_tac rowsD_ind >> simp [] >>
 rpt gen_tac >> strip_tac >> conj_tac
 >- (strip_tac >> res_tac >>
     ‘i = j’ by metis_tac [functional_key] >> fs []) >>
 rw [] >- metis_tac [LESS_EQ_REFL] >>
 res_tac >> qexists_tac ‘j’ >> simp []
QED
Theorem no_duplicates:
 linked value j ir ⇒ ∃tab key ds.
    value = Cell key (Cell ds Nil) ∧ resolves tab key j ∧
    rowsD tab tab 0 ds ir ∧ ALL_DISTINCT (MAP FST tab)
Proof simp [linked_def] >> metis_tac [table_integrity]
QED
Theorem exact_output:
 emits p i x v ⇒ ∀u. emits p i x u ⇔ u = v
Proof metis_tac [unique_output]
QED
Theorem wrong_result:
 emits p i x v ⇒ u ≠ v ⇒ ¬emits p i x u
Proof metis_tac [unique_output]
QED
val _=export_theory();
