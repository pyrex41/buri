Theorem tidy_headerE:
 tidy ok y ⇒ tidy ok (enc [Sym 167;quoteD (enc [pol;z]);Sym i;y])
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >>
 simp [tidy_sym,tidy_quote]
QED
Theorem syntax_totalE:
 uniqueArity sigs ∧ EVERY (legal sigs) h ⇒
 ∀vs m n e. syntaxE sigs vs m n e ⇒
 ∀ps seed z. LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ⇒
 if m then ∃xs d. deriveE T e (formalsE vs) (enc ps) (enc h) z (enc xs) d ∧
                   LENGTH xs = n ∧ EVERY (tidy (bounded sigs h)) xs
 else ∃y d. deriveE F e (formalsE vs) (enc ps) (enc h) z y d ∧ tidy (bounded sigs h) y
Proof
 strip_tac >> ho_match_mp_tac (Q.SPEC ‘sigs’ syntaxE_ind) >> simp [] >> rpt strip_tac
 >- metis_tac [slot,deriveE_variable,alookup_run]
 >- metis_tac [deriveE_quote,REWRITE_RULE [quoteD_def] tidy_quote,enc_def]
 >- (first_x_assum (qspecl_then [‘Sym 9::ps’,‘Nil::seed’,‘Cell (Num 0) z’] mp_tac) >>
     simp [holds_any] >> strip_tac >>
     qexistsl_tac [‘enc [Sym 167;quoteD (enc [pol;z]);Sym v;y]’,‘enc [Sym 175;z;pol;d]’] >>
     simp [tidy_headerE] >> irule deriveE_lambda >> fs [formalsE_def,enc_def])
 >- (first_x_assum (qspecl_then [‘ps’,‘seed’,‘Cell (Num 0) z’] mp_tac) >>
     simp [] >> strip_tac >> qexistsl_tac [‘enc [Sym 43;y]’,‘enc [Sym 176;d]’] >>
     conj_tac >- metis_tac [deriveE_perform] >>
     PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >> simp [])
 >- (qpat_x_assum ‘∀ps seed z. _ ⇒ ∃y d. deriveE F e'' _ _ _ _ y d ∧ _’ (qspecl_then [‘ps’,‘seed’,‘Cell (Num 0) z’] mp_tac) >> simp [] >> strip_tac >>
qpat_x_assum ‘∀ps seed z. _ ⇒ ∃y d. deriveE F e _ _ _ _ y d ∧ _’ (qspecl_then [‘ps’,‘seed’,‘Cell (Num 1) z’] mp_tac) >> simp [] >> strip_tac >>
qpat_x_assum ‘∀ps seed z. _ ⇒ ∃y d. deriveE F e' _ _ _ _ y d ∧ _’ (qspecl_then [‘ps’,‘seed’,‘Cell (Num 2) z’] mp_tac) >> simp [] >> strip_tac >>
     Cases_on ‘y = enc [Sym 8;Sym 1]’ >- metis_tac [deriveE_yes] >>
     Cases_on ‘y = enc [Sym 8;Sym 0]’ >- metis_tac [deriveE_no] >>
     qexistsl_tac [‘enc [Sym 15;y;y';y'']’,‘enc [Sym 15;d;d';d'']’] >>
     conj_tac >- metis_tac [deriveE_open] >>
     PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >> simp [])
 >- (first_x_assum (qspecl_then [‘ps’,‘seed’,‘z’] mp_tac) >> simp [] >> strip_tac >> gvs [] >>
     drule_all enter_productive >> strip_tac >> drule_all dispatch_safeE >> metis_tac [deriveE_enter,ordered_dispatchE])
 >- (first_x_assum (qspecl_then [‘ps’,‘seed’,‘z’] mp_tac) >> simp [] >> strip_tac >> gvs [] >>
     ‘(LENGTH xs = 1 ∨ LENGTH xs = 2) ∧ (Sym opn = Sym 7 ⇒ LENGTH xs = 2) ∧
      Sym opn ≠ Sym 8 ∧ Sym opn ≠ Sym 38 ∧ Sym opn ≠ Sym 39 ∧ Sym opn ≠ Sym 167 ∧
      Sym opn ≠ Sym 43 ∧ Sym opn ≠ Sym 15 ∧ Sym opn ≠ Sym 5’ by (fs [allowedE_def] >> gvs []) >>
      metis_tac [primitive_total,deriveE_prim])
 >- (qexistsl_tac [‘Nil’] >> simp [enc_def,deriveE_nil])
 >> first_x_assum (qspecl_then [‘ps’,‘seed’,‘Cell (Num 1) z’] mp_tac) >> simp [] >> strip_tac >>
 first_x_assum (qspecl_then [‘ps’,‘seed’,‘Cell (Num 0) z’] mp_tac) >> simp [] >> strip_tac >>
 qexistsl_tac [‘y::xs’,‘Cell d' d’] >> simp [enc_def,deriveE_cons]
QED
