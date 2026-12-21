open ReadyTheory ActiveKeysTheory ActiveSearchTheory DerivationsTheory IssuedTheory WorkProofTheory;
val hl=path "holes" and ent=path "enter" and sh=path "shapeof";
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem active_holes_run:
 ∀xs. wcalls ^hl [enc xs] (blanks (LENGTH xs))
Proof
 Induct >- (simp [blanks_def,enc_def] >> direct "holes") >>
 gen_tac >> pop_assum mp_tac >> simp [blanks_def,enc_def] >> step "holes" 1
QED
Theorem active_actuals_run:
 ∀xs. wcalls ^act [enc xs;blanks (LENGTH xs)] (enc xs)
Proof
 ‘wcalls ^kn [Sym 9] (Sym 0)’ by
 (simp [wcalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> simp (pairD_def :: eqn "known" :: sim)) >>
 Induct >- (simp [blanks_def,enc_def] >> direct "actuals") >>
 gen_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
 simp [blanks_def,enc_def,GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "actuals" 2
QED
Theorem active_frontier:
 wcalls ^ent [f;enc xs;Nil] (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])
Proof
 ‘wcalls ^fo [f;enc xs;blanks (LENGTH xs);Sym 82]
    (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])’ by
 (mp_tac (SPEC “xs:datum list” active_actuals_run) >> simp [enc_def,canonical_def] >> step "fold" 1) >>
 pop_assum mp_tac >> mp_tac (SPEC “xs:datum list” active_holes_run) >>
 simp [GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "enter" 2
QED
Definition legal_def:
 legal sigs key ⇔ ∃f ps vs. key = enc [f;enc ps] ∧ MEM (f,LENGTH ps) sigs ∧ LIST_REL holds ps vs
End
Definition bounded_def:
 bounded sigs hist key ⇔ legal sigs key ∧ (hist = [] ⇒ MEM key (MAP (UNCURRY canonical) sigs))
End
Definition uniqueArity_def:
 uniqueArity sigs ⇔ ∀f m n. MEM (f,m) sigs ∧ MEM (f,n) sigs ⇒ m=n
End
Theorem blanks_ok:
 ∀n. ∃ps vs. blanks n = enc ps ∧ LENGTH ps = n ∧ LIST_REL holds ps vs
Proof
 Induct >> simp [blanks_def,enc_def] >> pop_assum strip_assume_tac >> qexistsl_tac [‘Sym 9::ps’,‘Nil::vs’] >> simp [enc_def,holds_any]
QED
Theorem bounded_blank:
 MEM (f,n) sigs ⇒ bounded sigs [] (canonical f n)
Proof
 strip_tac >> simp [bounded_def,legal_def,MEM_MAP] >> reverse conj_tac
 >- (qexists_tac ‘(f,n)’ >> simp []) >>
 mp_tac (Q.SPEC ‘n’ blanks_ok) >> strip_tac >> qexistsl_tac [‘f’,‘ps’,‘vs’] >> simp [canonical_def]
QED
Theorem compatible_history:
 uniqueArity sigs ∧ MEM (f,LENGTH ps) sigs ∧ EVERY (legal sigs) h ⇒ EVERY (ancestor f ps) h
Proof
 rw [EVERY_MEM,ancestor_def] >> fs [EVERY_MEM,legal_def,uniqueArity_def] >>
 res_tac >> metis_tac []
QED
Theorem shapes_total:
 ∀xs. EVERY (tidy okey) xs ⇒
 ∃ps vs. LIST_REL (λx p. wcalls ^sh [x] p) xs ps ∧ LIST_REL holds ps vs
Proof
 Induct >> simp [] >>
 rpt strip_tac >> res_tac >> drule tidy_parts >> strip_tac >>
 qexistsl_tac [‘p::ps’,‘v::vs’] >> simp []
QED
Theorem prune_tidy:
 ∀ps xs. EVERY (tidy okey) xs ⇒ EVERY (tidy okey) (prune ps xs)
Proof Induct >> Cases_on ‘xs’ >> simp [prune_def] >> rw [] >> simp []
QED
Theorem tidy_edge:
 okey k ∧ EVERY (tidy okey) xs ⇒ tidy okey (enc [Sym 39;k;enc xs;why])
Proof
 strip_tac >> simp [enc_def] >> irule tidy_other >> simp [] >>
 ‘EVERY (scanned F okey) xs’ by (fs [EVERY_MEM] >> metis_tac [tidy_parts]) >>
 drule scan_list >> simp [scanned_def] >> strip_tac >>
 qexists_tac ‘k::ks’ >> simp [scan_edge]
QED


Theorem enter_productive:
 uniqueArity sigs ∧ MEM (f,LENGTH xs) sigs ∧ EVERY (legal sigs) h ∧
 EVERY (tidy (bounded sigs h)) xs ⇒
 ∃y. wcalls ^ent [f;enc xs;enc h] y ∧ tidy (bounded sigs h) y
Proof
 strip_tac >> Cases_on ‘h’
 >- (qexists_tac ‘enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82]’ >>
     fs [enc_def,REWRITE_RULE [enc_def] active_frontier] >>
     irule (REWRITE_RULE [enc_def] tidy_edge) >> simp [bounded_blank]) >>
 drule shapes_total >> strip_tac >>
 ‘LENGTH ps = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘EVERY (ancestor f ps) (h'::t)’ by metis_tac [compatible_history] >>
 drule_all enter_ok >> strip_tac >> qexists_tac ‘edgeD f rs xs why’ >>
 simp [edgeD_def] >> irule tidy_edge >> simp [prune_tidy,bounded_def,legal_def] >>
 metis_tac [LIST_REL_LENGTH]
QED

