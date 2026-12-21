open GrammarTheory ReadyTheory ActiveKeysTheory FrontierTheory PrimitivesTheory ProjectionTheory DerivationsTheory;
Theorem tidy_lam:
 tidy okey y ⇒ tidy okey (enc [Sym 42;Sym i;y])
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >> simp [tidy_sym]
QED
Theorem tidy_eff:
 tidy okey y ⇒ tidy okey (enc [Sym 43;y])
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >> simp []
QED
Theorem branch_ok:
 derives F g ns ps h guard ∧ tidy okey guard ∧
 derives F a ns ps h y ∧ tidy okey y ∧ derives F c ns ps h z ∧ tidy okey z ⇒
 ∃u. derives F (enc [Sym 15;g;a;c]) ns ps h u ∧ tidy okey u
Proof
 strip_tac >> Cases_on ‘guard = enc [Sym 8;Sym 1]’ >- metis_tac [derives_yes] >>
 Cases_on ‘guard = enc [Sym 8;Sym 0]’ >- metis_tac [derives_no] >>
 qexists_tac ‘enc [Sym 15;guard;y;z]’ >> conj_tac >- metis_tac [derives_open] >>
 PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >> simp []
QED
Theorem syntax_op_total:
 allowed opn (LENGTH xs) ∧ derives T args ns ps h (enc xs) ∧ EVERY (tidy okey) xs ⇒
 ∃u. derives F (Cell (Sym opn) args) ns ps h u ∧ tidy okey u
Proof
 strip_tac >>
 ‘(LENGTH xs = 1 ∨ LENGTH xs = 2) ∧ (Sym opn = Sym 7 ⇒ LENGTH xs = 2) ∧
 Sym opn ≠ Sym 8 ∧ Sym opn ≠ Sym 38 ∧ Sym opn ≠ Sym 39 ∧ Sym opn ≠ Sym 42 ∧
 Sym opn ≠ Sym 43 ∧ Sym opn ≠ Sym 15 ∧ Sym opn ≠ Sym 5’ suffices_by
 (disch_tac >> metis_tac [primitive_total,derives_prim]) >>
 fs [allowed_def] >> gvs []
QED
Theorem syntax_total:
 uniqueArity sigs ∧ EVERY (legal sigs) h ⇒
 ∀vs m n e. syntax sigs vs m n e ⇒
 ∀ps seed. LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ⇒
 if m then ∃xs. derives T e (formals vs) (enc ps) (enc h) (enc xs) ∧
                   LENGTH xs = n ∧ EVERY (tidy (bounded sigs h)) xs
 else ∃y. derives F e (formals vs) (enc ps) (enc h) y ∧ tidy (bounded sigs h) y
Proof
 strip_tac >> ho_match_mp_tac (Q.SPEC ‘sigs’ syntax_ind) >> simp [] >> rpt strip_tac
 >- metis_tac [slot,derives_variable,wlookup_run]
 >- (qexists_tac ‘enc [Sym 8;z]’ >> simp [derives_quote] >> metis_tac [quoteD_def,enc_def,tidy_quote])
 >- (first_x_assum (qspecl_then [‘Sym 9::ps’,‘Nil::seed’] mp_tac) >>
     simp [holds_any] >> strip_tac >> qexists_tac ‘enc [Sym 42;Sym v;y]’ >>
     conj_tac >- (irule derives_lambda >> fs [formals_def,enc_def]) >> simp [tidy_lam])
 >- (res_tac >> metis_tac [tidy_eff,derives_perform])
 >- (res_tac >> metis_tac [branch_ok])
 >- (res_tac >> gvs [] >> metis_tac [enter_productive,derives_enter])
 >- (res_tac >> metis_tac [syntax_op_total])
 >- simp [enc_def,derives_nil]
 >> res_tac >> qexists_tac ‘y::xs'’ >> simp [enc_def,derives_cons]
QED

