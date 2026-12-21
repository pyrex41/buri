open HolKernel Parse boolLib bossLib listTheory arithmeticTheory SpecializeTheory RawTheory DynDriveTheory ActiveKeysTheory ActiveSearchTheory AllocationKeysTheory HelpersETheory ColumnsETheory RulesETheory; val _=new_theory "TotalE";
Definition allowedE_def:
 allowedE (opn:num) (n:num) ⇔
 (n=1 ∧ MEM opn [19;20;23;37;58]) ∨
 (n=2 ∧ MEM opn [7;16;17;29;62;63;126;134])
End
Inductive syntaxE:
[~var:] MEM i vs ⇒ syntaxE sigs vs F 0 (Sym i)
[~quote:] syntaxE sigs vs F 0 (enc [Sym 8;z])
[~lam:] syntaxE sigs (v::vs) F 0 e ⇒ syntaxE sigs vs F 0 (enc [Sym 167;pol;Sym v;e])
[~perform:] syntaxE sigs vs F 0 e ⇒ syntaxE sigs vs F 0 (enc [Sym 43;e])
[~branch:] syntaxE sigs vs F 0 g ∧ syntaxE sigs vs F 0 a ∧ syntaxE sigs vs F 0 c ⇒
 syntaxE sigs vs F 0 (enc [Sym 15;g;a;c])
[~call:] MEM (Sym f,n) sigs ∧ syntaxE sigs vs T n args ⇒
 syntaxE sigs vs F 0 (Cell (Sym 5) (Cell (Sym f) args))
[~op:] allowedE opn n ∧ syntaxE sigs vs T n args ⇒
 syntaxE sigs vs F 0 (Cell (Sym opn) args)
[~nil:] syntaxE sigs vs T 0 Nil
[~cons:] syntaxE sigs vs F 0 x ∧ syntaxE sigs vs T n xs ⇒
 syntaxE sigs vs T (SUC n) (Cell x xs)
End
Definition formalsE_def:
 formalsE vs = enc (MAP Sym vs)
End
Theorem here:
 holds pat z ⇒ ∃v. binding (Sym i) (Cell (Sym i) ns) (Cell pat ps) v ∧ HelpersE$tidy okey v
Proof
 PURE_ONCE_REWRITE_TAC [holds_cases] >> strip_tac >> gvs []
 >- metis_tac [binding_dynamic,tidy_sym]
 >- (qexists_tac ‘quoteD z’ >> conj_tac >- simp [quoteD_def,REWRITE_RULE [enc_def] binding_static] >> simp [tidy_quote])
 >> qexists_tac ‘HelpersE$vw p q (Sym i)’ >> conj_tac
 >- simp [vw_def,shapeD_def,binding_shape]
 >> metis_tac [tidy_view,tidy_parts,tidy_sym]
QED
Theorem slot:
 ∀vs ps seed i. MEM i vs ∧ LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ⇒
 ∃v. binding (Sym i) (formalsE vs) (enc ps) v ∧ HelpersE$tidy okey v
Proof
 Induct >> Cases_on ‘ps’ >> simp [] >> rpt gen_tac >>
 Cases_on ‘i=h'’ >> simp [] >> strip_tac >>
 PURE_ONCE_REWRITE_TAC [formalsE_def] >> simp [enc_def]
 >- metis_tac [here] >>
 fs [formalsE_def] >> metis_tac [binding_skip,datum_11]
QED
Theorem tidy_headerE:
 HelpersE$tidy ok y ⇒ HelpersE$tidy ok (enc [Sym 167;quoteD (enc [pol;z]);Sym i;y])
Proof
 strip_tac >> PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule ordinary >>
 simp [tidy_sym,tidy_quote]
QED
Theorem syntax_totalE:
 HelpersE$uniqueArity sigs ∧ EVERY (HelpersE$legal sigs) h ⇒
 ∀vs m n e. syntaxE sigs vs m n e ⇒
 ∀ps seed z. LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ⇒
 if m then ∃xs d. deriveE T e (formalsE vs) (enc ps) (enc h) z (enc xs) d ∧
                   LENGTH xs = n ∧ EVERY (HelpersE$tidy (HelpersE$bounded sigs h)) xs
 else ∃y d. deriveE F e (formalsE vs) (enc ps) (enc h) z y d ∧ HelpersE$tidy (HelpersE$bounded sigs h) y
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
val _=export_theory();
