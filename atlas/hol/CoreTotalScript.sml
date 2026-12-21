open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open LinkTheory CoreReadTheory FrontTheory RawTheory GrammarTheory EveryRowTheory TotalityTheory;
val _=new_theory "CoreTotal";
Definition signatures_def:
 signatures (p:functions) = MAP (λ(i,vs,e). (Sym i,LENGTH vs)) p
End
Definition packed_def:
 packed (p:functions) = MAP (λ(i,vs,e). rowD (Sym i) (formals vs) (pack e)) p
End
Theorem formals_eq:
 ∀vs. formals vs = paramsD vs
Proof Induct >> fs [formals_def,paramsD_def,enc_def]
QED
Theorem packed_eq:
 ∀p. enc (packed p) = rawCode p
Proof Induct >> simp [enc_def,packed_def,rawCode_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [formals_eq,rowD_def,enc_def,packed_def,rawCode_def]
QED
Theorem lookup_sig:
 ∀p. ALOOKUP p i = SOME (vs,e) ⇒ MEM (Sym i,LENGTH vs) (signatures p)
Proof
 Induct >> simp [signatures_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [signatures_def,ALOOKUP_def] >> rw [] >> gvs []
QED
Theorem inv_form:
 syntax sigs vs F 0 f ∧ syntax sigs vs T 1 a ⇒
 syntax sigs vs F 0 (Cell (Sym 126) (Cell f a))
Proof
 strip_tac >> irule syntax_op >> qexists_tac ‘SUC 1’ >>
 simp [allowed_def,syntax_cons] >> metis_tac [syntax_cons]
QED
Theorem seq_form:
 syntax sigs vs F 0 a ∧ syntax sigs vs F 0 b ⇒
 syntax sigs vs F 0 (Cell (Sym 134) (Cell a (Cell b Nil)))
Proof
 strip_tac >> irule syntax_op >> qexists_tac ‘SUC (SUC 0)’ >> conj_tac
 >- simp [allowed_def] >> metis_tac [syntax_cons,syntax_nil]
QED
Theorem op_form:
 opr ≠ SetK ∧ opr ≠ ValueK ∧
 syntax sigs vs T (if MEM opr [HdK;TlK;PairK;NumK;RaiseK;PerformK] then 1 else 2) args ⇒
 syntax sigs vs F 0 (Cell (Sym (opTag opr)) args)
Proof
 Cases_on ‘opr = PerformK’
 >- (simp [opTag_def] >> strip_tac >> pop_assum (mp_tac o PURE_ONCE_REWRITE_RULE [syntax_cases]) >>
     simp [] >> rpt strip_tac >> gvs [] >>
     qpat_x_assum ‘syntax _ _ T _ _’ (mp_tac o PURE_ONCE_REWRITE_RULE [syntax_cases]) >>
     simp [] >> metis_tac [REWRITE_RULE [enc_def] syntax_perform]) >>
 strip_tac >> irule syntax_op >>
 qexists_tac ‘if MEM opr [HdK;TlK;PairK;NumK;RaiseK;PerformK] then 1 else 2’ >>
 simp [] >> Cases_on ‘opr’ >> fs [opTag_def,allowed_def]
QED
Theorem core_syntax:
 ∀e m vs. core m e ∧ valid p vs e ⇒
 syntax (signatures p) vs m (if m then argc e else 0) (pack e)
Proof
 Induct >> simp [core_def,valid_def,pack_def,argc_def] >> rpt strip_tac >> gvs []
 >> TRY res_tac >> fs [] >> TRY (metis_tac [syntax_nil,syntax_var,REWRITE_RULE [enc_def] syntax_quote,seq_form,inv_form,REWRITE_RULE [enc_def] syntax_branch,syntax_cons,op_form] >> NO_TAC) >- (Cases_on ‘o'’ >> gvs [valid_def,pack_def] >> irule (REWRITE_RULE [enc_def] syntax_lam) >> res_tac >> fs [])
 >- (irule syntax_call >> qexists_tac ‘argc e’ >> Cases_on ‘ALOOKUP p n’ >> fs [] >>
     PairCases_on ‘x’ >> fs [] >> metis_tac [lookup_sig])
 >> irule op_form >> fs []
QED
Theorem packed_table:
 ∀ds. entries ds ∧ EVERY (λ(i,vs,e). ALL_DISTINCT vs ∧ valid p vs e) ds ⇒
 tableOK (signatures p) (packed ds) (signatures ds)
Proof
 Induct >> simp [entries_def,packed_def,signatures_def,tableOK_nil] >>
 gen_tac >> PairCases_on ‘h’ >> fs [entries_def,packed_def,signatures_def] >>
 rpt strip_tac >> irule tableOK_cons >> simp [] >>
 metis_tac [SIMP_RULE (srw_ss()) [signatures_def] (Q.SPECL [‘h2’,‘F’,‘h1’] core_syntax)]
QED
Theorem sig_names:
 ∀p. ALL_DISTINCT (MAP FST p) ⇒ ALL_DISTINCT (MAP FST (signatures p))
Proof
 Induct >> simp [signatures_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [signatures_def,MEM_MAP,pairTheory.EXISTS_PROD] >> metis_tac []
QED
Theorem admissible_wf:
 admissible p ⇒ wellformed (packed p) (signatures p)
Proof
 simp [admissible_def,wellformed_def] >> rpt strip_tac
 >- metis_tac [packed_table]
 >- metis_tac [sig_names]
 >> drule lookup_sig >> simp []
QED
open WitnessDataTheory;
Theorem core_productive:
 admissible p ⇒ ∃z m. ∀n. m ≤ n ⇒
 run onlineV2 n [F;F;F;F;F] [rawCode p;s] unused = ret z
Proof
 strip_tac >> drule admissible_wf >> disch_then (mp_tac o MATCH_MP unconditional_productivity) >>
 simp [packed_eq]
QED

open pred_setTheory AgendaTheory ActiveKeysTheory;
Theorem table_size:
 ∀p ss. tableOK sigs p ss ⇒ LENGTH p = LENGTH ss
Proof ho_match_mp_tac (Q.SPEC ‘sigs’ tableOK_ind) >> simp []
QED
Theorem frontier_count:
 wellformed p sigs ⇒ FINITE (set (MAP (UNCURRY canonical) sigs)) ∧
 CARD (set (MAP (UNCURRY canonical) sigs)) ≤ LENGTH p
Proof
 simp [wellformed_def] >> strip_tac >> drule table_size >> strip_tac >>
 metis_tac [CARD_LIST_TO_SET,LENGTH_MAP]
QED
Theorem pin_argc:
 ∀a vs esc fs. argc (pin p vs esc fs a) = argc a
Proof Induct >> simp [pin_def,argc_def,keep_def] >> rw [] >> TRY CASE_TAC >> simp [argc_def]
QED
Theorem widen:
 ∀a vs ws. valid p vs a ∧ set vs ⊆ set ws ⇒ valid p ws a
Proof
 Induct >> fs [valid_def,SUBSET_DEF] >> rpt strip_tac >> TRY (Cases_on ‘o'’ >> fs [valid_def]) >> metis_tac [MEM]
QED
Theorem found_in:
 ∀vs. FIND g vs = SOME x ⇒ MEM x vs
Proof Induct >> simp [FIND_thm] >> rw [] >> fs []
QED
Theorem keep_valid:
 valid p vs l ⇒ valid p vs (keep vs orig l)
Proof
 simp [keep_def] >> strip_tac >> CASE_TAC >> simp [valid_def,argc_def] >>
 metis_tac [found_in,widen,SUBSET_DEF,MEM]
QED
Theorem pin_valid:
 ∀a m vs esc fs. core m a ∧ valid p vs a ⇒ valid (pinned p) vs (pin p vs esc fs a)
Proof
 Induct >> simp [pin_def,core_def,valid_def,pin_argc] >> rpt strip_tac >> res_tac >> fs []
 >- (Cases_on ‘o'’ >> gvs [valid_def] >> rw [] >> TRY (irule keep_valid) >> simp [valid_def])
 >> simp [pinned_def,lookup_rows] >> Cases_on ‘ALOOKUP p n’ >> fs [] >> PairCases_on ‘x’ >> fs []
QED



Theorem pin_rows_valid:
 ∀ds. entries ds ∧ EVERY (λ(i,vs,b). ALL_DISTINCT vs ∧ valid p vs b) ds ⇒
 EVERY (λ(i,vs,b). ALL_DISTINCT vs ∧ valid (pinned p) vs b) (rows (λvs b. pin p vs T [] b) ds)
Proof
 Induct >> simp [entries_def,rows_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [entries_def,rows_def] >> metis_tac [pin_valid]
QED
Theorem row_names:
 ∀ds. MAP FST (rows f ds) = MAP FST ds
Proof
 Induct >> simp [rows_def] >> gen_tac >> PairCases_on ‘h’ >> fs [rows_def]
QED
Theorem pin_admissible:
 admissible p ⇒ admissible (pinned p)
Proof
 simp [admissible_def] >> rpt strip_tac
 >- simp [pinned_def,pinned_entries]
 >- simp [pinned_def,row_names]
 >- simp [pinned_def,lookup_rows]
 >> metis_tac [pin_rows_valid,pinned_def]
QED
Theorem source_productive:
 sourceD ds = SOME obj ⇒ ∃z m. ∀n. m ≤ n ⇒
 run onlineV2 n [F;F;F;F;F] [obj;s] unused = ret z
Proof
 simp [sourceD_def] >> strip_tac >> gvs [] >> metis_tac [pin_admissible,core_productive]
QED
val _=export_theory();
