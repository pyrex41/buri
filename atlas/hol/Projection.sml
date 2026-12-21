open ActiveKeysTheory ReadyTheory;
val [mt0,pj,prim]=map path ["material","project","primitive"];
Theorem material_total:
 holds pat u ∧ tidy okey base ⇒ ∃y. wcalls ^mt0 [pat;base] y ∧ tidy okey y
Proof
 PURE_ONCE_REWRITE_TAC [holds_cases] >> strip_tac >> gvs []
 >- (qexists_tac ‘base’ >> simp [] >> direct "material")
 >- (qexists_tac ‘quoteD u’ >> simp [tidy_quote,quoteD_def] >> direct "material")
 >> qexists_tac ‘vw p q base’ >> conj_tac
 >- (simp [vw_def,shapeD_def] >> direct "material")
 >> metis_tac [tidy_view,tidy_parts]
QED
Theorem ordinary:
 opn ≠ Sym 8 ∧ opn ≠ Sym 38 ∧ opn ≠ Sym 39 ∧ opn ≠ Sym 7 ∧ EVERY (tidy okey) xs ⇒
 tidy okey (Cell opn (enc xs))
Proof
 strip_tac >> irule tidy_other >> simp [] >> irule scan_op >> fs [EVERY_MEM] >> metis_tac [tidy_parts]
QED
Theorem project_total:
 holds a u ∧ holds pat v ∧ scanned F okey z ∧ tidy okey (Cell opn xs) ⇒
 ∃y. wcalls ^pj [opn;vw a pat z;xs] y ∧ tidy okey y
Proof
 strip_tac >> Cases_on ‘opn = Sym 37’
 >- (qexists_tac ‘quoteD (Sym 1)’ >> simp [tidy_quote,quoteD_def] >> direct "project") >>
 ‘tidy okey (enc [Sym 19;z]) ∧ tidy okey (enc [Sym 20;z])’ by
 (conj_tac >> PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule tidy_other >> simp [] >> irule scan_op >> simp []) >>
 Cases_on ‘opn = Sym 19’
 >- (‘∃y. wcalls ^mt0 [a;enc [Sym 19;z]] y ∧ tidy okey y’ by metis_tac [material_total] >>
    qexists_tac ‘y’ >> simp [] >> qpat_x_assum ‘wcalls _ _ _’ mp_tac >>
    simp [vw_def,shapeD_def,enc_def] >> step "project" 1) >>
 Cases_on ‘opn = Sym 20’
 >- (‘∃y. wcalls ^mt0 [pat;enc [Sym 20;z]] y ∧ tidy okey y’ by metis_tac [material_total] >>
    qexists_tac ‘y’ >> simp [] >> qpat_x_assum ‘wcalls _ _ _’ mp_tac >>
    simp [vw_def,shapeD_def,enc_def] >> step "project" 1) >>
 qexists_tac ‘Cell opn xs’ >> simp [vw_def,shapeD_def,enc_def] >> direct "project"
QED
