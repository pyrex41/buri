open EveryRowTheory GrammarTheory ReadyTheory ActiveKeysTheory FrontierTheory DerivationsTheory DriveTotalTheory AgendaTheory pred_setTheory;
val mn=path "main"; open WorkProofTheory;
Definition meets_def:
 meets p sigs k h dyn y ks ⇔
 ((k,h) ∈ scope sigs ⇒ planned p k (history p k h) dyn y ∧ scan F y ks) ∧
 EVERY (bounded sigs (pathH p k h)) ks
End
Theorem choose_rows:
 wellformed p sigs ⇒ ∃f g next. ∀k h. meets p sigs k h (f k h) (g k h) (next k h)
Proof
 strip_tac >>
 ‘∀k h. ∃dyn y ks. meets p sigs k h dyn y ks’ by
 (rpt gen_tac >> Cases_on ‘(k,h) ∈ scope sigs’ >> simp [meets_def]
  >- metis_tac [row_total] >> qexists_tac ‘[]’ >> simp []) >>
 pop_assum mp_tac >> simp [SKOLEM_THM]
QED
Theorem finite_frontier:
 (∀k h. meets p sigs k h (f k h) (g k h) (next k h)) ⇒
 closed next (scope sigs) ∧ frontier_keys p next sigs
Proof
 simp [closed_def,frontier_keys_def,meets_def,EVERY_MEM,bounded_def,pathH_def,scope_def] >>
 rpt strip_tac >> metis_tac [NOT_LESS]
QED
Theorem all_sources:
 wellformed p sigs ⇒
 ∃f g next d out.
   (∀z. wcalls ^mn [enc p;s] z ⇔ z = enc [rootKey s;recordsD f g out;certs d out]) ∧
   (∀k h. (k,h) ∈ scope sigs ⇒ justified p k (history p k h) (f k h) (g k h) (d k h)) ∧
   set out ⊆ scope sigs ∧ ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
   (∀k h. MEM (k,h) out ⇒ set (next k h) ⊆ set (MAP FST out) ∧ scan F (g k h) (next k h)) ∧
   (∀k h x. LENGTH p ≤ LENGTH h ∧ MEM x (next k h) ⇒ MEM x (MAP (UNCURRY canonical) sigs))
Proof
 strip_tac >> drule choose_rows >> strip_tac >>
 drule finite_frontier >> strip_tac >>
 ‘(rootKey s,[]) ∈ scope sigs’ by metis_tac [root_legal] >>
 ‘∀k h. (k,h) ∈ scope sigs ⇒ planned p k (history p k h) (f k h) (g k h) ∧ scan F (g k h) (next k h)’ by metis_tac [meets_def] >>
 drule_all proof_producing_graph >> strip_tac >>
 qexistsl_tac [‘f’,‘g’,‘next’,‘d’,‘out’] >>
 fs [frontier_keys_def,SUBSET_DEF] >> metis_tac []
QED
Theorem unconditional_productivity:
 wellformed p sigs ⇒ ∃z m. ∀n. m ≤ n ⇒ run onlineV2 n ^mn [enc p;s] unused = ret z
Proof
 strip_tac >> mp_tac (Q.INST [‘s’|->‘s’] all_sources) >>
 simp [] >> rpt strip_tac >>
 qexists_tac ‘enc [rootKey s;recordsD f g out;certs d out]’ >>
 qpat_x_assum ‘∀z. wcalls _ _ z ⇔ _’ (qspec_then ‘enc [rootKey s;recordsD f g out;certs d out]’ mp_tac) >>
 simp [wcalls_def,yields_def]
QED
