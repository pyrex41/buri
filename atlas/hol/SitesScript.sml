open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory CoreReadTheory UniversalTheory FrontTheory;
val _=new_theory "Sites";
open OrderTheory;
Definition sites_def:
 sites start count = GENLIST (λk. start+k) count
End
Theorem sites_append:
 sites i m ++ sites (i+m) n = sites i (m+n)
Proof
 rw [sites_def] >>
 PURE_ONCE_REWRITE_TAC [SPECL [“m:num”,“n:num”] ADD_COMM] >>
 PURE_REWRITE_TAC [GENLIST_APPEND] >>
 AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]
QED
Theorem sites_step:
 n::sites (SUC n) k = sites n (SUC k)
Proof simp [sites_def,GENLIST_CONS,combinTheory.o_DEF,ADD_CLAUSES] >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]
QED
Theorem label_sites:
 ∀e t n. core t e ⇒ locations (labelExp n e) = sites n (span e)
Proof
 Induct >> simp [core_def,labelExp_def,locations_def,span_def] >> rw [] >>
 rpt (qpat_x_assum ‘∀t n. core t _ ⇒ _’ (fn th =>
   first_assum (fn h => assume_tac (MATCH_MP th h)))) >>
 simp [span_def,sites_append,sites_step,locations_def] >> TRY (simp [sites_def] >> NO_TAC)
QED


Definition allSites_def:
 allSites (p:functions) = FLAT (MAP (λ(i,ps,e). locations e) p)
End
Theorem all_labels:
 ∀p n. entries p ⇒ allSites (labels n p) = sites n (LENGTH (allSites p))
Proof
 Induct >- simp [allSites_def,labels_def,sites_def] >>
 gen_tac >> PairCases_on ‘h’ >>
 fs [entries_def,labels_def,allSites_def] >> rw [] >>
 simp [Q.SPECL [‘h2’,‘F’,‘n’] label_sites,span_def,sites_append]
QED
Theorem ordered_table:
 entries p ⇒ ordered (table (rawCode p))
Proof
 rw [ordered_def,raw_entry] >>
 PURE_REWRITE_TAC [GSYM allSites_def] >>
 simp [all_labels,sites_def] >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]
QED
val _=export_theory();


