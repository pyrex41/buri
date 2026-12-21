open GrammarTheory ReadyTheory ActiveKeysTheory FrontierTheory DerivationsTheory DriveTotalTheory AgendaTheory pred_setTheory;
Inductive tableOK:
[~nil:] tableOK sigs [] []
[~cons:] ALL_DISTINCT vs ∧ syntax sigs vs F 0 e ∧ tableOK sigs ds ss ⇒
 tableOK sigs (rowD (Sym i) (formals vs) e::ds) ((Sym i,LENGTH vs)::ss)
End
Definition wellformed_def:
 wellformed p sigs ⇔ tableOK sigs p sigs ∧ ALL_DISTINCT (MAP FST sigs) ∧ MEM (Sym 2,2) sigs
End
Theorem arities:
 ∀ss:(datum#num) list. ALL_DISTINCT (MAP FST ss) ⇒ uniqueArity ss
Proof
 Induct >> simp [uniqueArity_def] >> gen_tac >> PairCases_on ‘h’ >>
fs [uniqueArity_def,MEM_MAP] >> rpt strip_tac >> gvs [] >> metis_tac [pairTheory.FST]
QED
Theorem select_all:
 uniqueArity sigs ∧ EVERY (legal sigs) h ⇒
 ∀p ss. tableOK sigs p ss ⇒ set ss ⊆ set sigs ⇒
 ∀f ps seed. MEM (f,LENGTH ps) ss ∧ LIST_REL holds ps seed ⇒
 ∃dyn y. planned p (enc [f;enc ps]) (enc h) dyn y ∧ tidy (bounded sigs h) y
Proof
 strip_tac >> ho_match_mp_tac (Q.SPEC ‘sigs’ tableOK_ind) >>
 simp [INSERT_SUBSET] >> rpt gen_tac >> strip_tac >> strip_tac >>
 rpt gen_tac >> Cases_on ‘f = Sym i’ >> simp []
 >- (strip_tac >>
   ‘LENGTH vs = LENGTH ps’ by (fs [uniqueArity_def,SUBSET_DEF] >> metis_tac []) >>
   ‘∃dyn. parametersD (formals vs) (enc ps) dyn’ by metis_tac [params_total] >>
   ‘∃y. derives F e (formals vs) (enc ps) (enc h) y ∧ tidy (bounded sigs h) y’ by
      (drule_all syntax_total >> simp [] >> metis_tac []) >>
   metis_tac [planned_here])
 >> metis_tac [planned_later]
QED
Definition scope_def:
 scope sigs = {(k,h) | legal sigs k ∧ EVERY (legal sigs) h}
End
Theorem root_legal:
 wellformed p sigs ⇒ (rootKey s,[]) ∈ scope sigs
Proof
 simp [wellformed_def,scope_def,rootKey_def,legal_def] >> strip_tac >>
 qexistsl_tac [‘s’,‘[Nil]’] >> simp [holds_any,REWRITE_RULE [quoteD_def] holds_literal,enc_def]
QED
Definition pathH_def:
 pathH p k h = if LENGTH h < LENGTH p then k::h else []
End
Theorem path_encoded:
 history p k h = enc (pathH p k h)
Proof rw [history_def,pathH_def,enc_def]
QED
Theorem row_total:
 wellformed p sigs ∧ (k,h) ∈ scope sigs ⇒
 ∃dyn y ks. planned p k (history p k h) dyn y ∧ scan F y ks ∧ EVERY (bounded sigs (pathH p k h)) ks
Proof
 strip_tac >>
 ‘EVERY (legal sigs) (pathH p k h)’ by (fs [scope_def] >> rw [pathH_def]) >>
 fs [wellformed_def,scope_def] >>
 ‘uniqueArity sigs’ by metis_tac [arities] >>
 qpat_x_assum ‘legal sigs k’ (strip_assume_tac o REWRITE_RULE [legal_def]) >>
 simp [path_encoded] >> metis_tac [select_all,SUBSET_REFL,tidy_parts,scanned_def]
QED



