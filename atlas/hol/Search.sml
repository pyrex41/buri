open KeysTheory;
Theorem whistle_ok:
 ∀h. EVERY (ancestor f ps) h ∧ LIST_REL holds ps ys ⇒
 ∃z. calls ^wh [f;enc ps;enc h] z ∧
 (z = Sym 0 ∨ ∃qs xs. z = enc qs ∧ LENGTH ps = LENGTH qs ∧ LIST_REL holds qs xs)
Proof
 Induct >> simp []
 >- (rpt strip_tac >> qexists_tac ‘Sym 0’ >> simp [enc_def] >> direct "whistle") >>
 rpt strip_tac >> qpat_x_assum ‘_ ⇒ _’ mp_tac >> impl_tac >- simp [] >>
 disch_then (qx_choose_then ‘z’ (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
 qpat_x_assum ‘ancestor _ _ _’ (strip_assume_tac o REWRITE_RULE [ancestor_def]) >>
 Cases_on ‘name=f’ 
 >- (qpat_x_assum ‘name=f ⇒ _’ (strip_assume_tac o UNDISCH o REWRITE_RULE [] ) >>
     ‘∃i. calls ^ga [enc qs;enc ps] (truth i)’ by metis_tac [embeds_ok] >>
     qexists_tac ‘if i then enc qs else z’ >> conj_tac
     >- (simp [] >> irule whistle_same >> simp []) >>
     Cases_on ‘i’ >> simp [] >> metis_tac []) >>
 qexists_tac ‘z’ >> simp [] >> qpat_x_assum ‘calls _ _ _’ mp_tac >> simp [enc_def] >> step "whistle" 1
QED


Theorem matches_same:
 calls ^ins [enc qs;enc ps] (truth i) ∧ calls ^mt [f;enc ps;enc h] z ⇒
 calls ^mt [f;enc ps;enc (enc [f;enc qs]::h)] (if i then enc qs else z)
Proof Cases_on ‘i’ >> simp [enc_def,truth_def] >> step "matches" 2
QED
Theorem matches_ok:
 ∀h. EVERY (ancestor f ps) h ∧ LIST_REL holds ps ys ⇒
 ∃z. calls ^mt [f;enc ps;enc h] z ∧
 (z = Sym 0 ∨ ∃qs. z = enc qs ∧ LIST_REL holds qs ys ∧ LIST_REL retains ps qs)
Proof
 Induct >> simp []
 >- (rpt strip_tac >> qexists_tac ‘Sym 0’ >> simp [enc_def] >> direct "matches")
  >> rpt strip_tac >> qpat_x_assum ‘_ ⇒ _’ mp_tac >> impl_tac >- simp [] >>
 disch_then (qx_choose_then ‘z’ (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
 qpat_x_assum ‘ancestor _ _ _’ (strip_assume_tac o REWRITE_RULE [ancestor_def]) >>
 Cases_on ‘name=f’ 
 >- (qpat_x_assum ‘name=f ⇒ _’ (strip_assume_tac o UNDISCH o REWRITE_RULE [] ) >>
     ‘∃i. calls ^ins [enc qs;enc ps] (truth i) ∧ (i ⇒ LIST_REL holds qs ys ∧ LIST_REL retains ps qs)’ by metis_tac [instance_ok] >>
     qexists_tac ‘if i then enc qs else z’ >> conj_tac
     >- (simp [] >> irule matches_same >> simp []) >>
     Cases_on ‘i’ >> simp [] >> metis_tac []) >>
 qexists_tac ‘z’ >> simp [] >> qpat_x_assum ‘calls _ _ _’ mp_tac >> simp [enc_def] >> step "matches" 1
QED
Definition prune_def:
 (prune [] xs = []) ∧
 (prune (p::ps) [] = []) ∧
 (prune (p::ps) (x::xs) =
   if staticD p then prune ps xs else x::prune ps xs)
End
Theorem known_ok:
 holds p v ⇒ calls ^kn [p] (truth (staticD p))
Proof
 rw [Once holds_cases] >> simp [staticD_def,shapeD_def,quoteD_def,truth_def] >> direct "known"
QED
Theorem actuals_cons:
 calls ^kn [p] (truth (staticD p)) ∧ calls ^act [enc xs;enc ps] (enc (prune ps xs)) ⇒
 calls ^act [enc (x::xs);enc (p::ps)] (enc (prune (p::ps) (x::xs)))
Proof
 Cases_on ‘staticD p’ >> simp [truth_def,enc_def,prune_def] >> step "actuals" 2
QED
Theorem actuals_ok:
 ∀ps vs xs. LIST_REL holds ps vs ∧ LENGTH ps = LENGTH xs ⇒
 calls ^act [enc xs;enc ps] (enc (prune ps xs))
Proof
 Induct >> Cases_on ‘xs’ >> simp [] >> rpt strip_tac >> gvs []
 >- (simp [prune_def,enc_def] >> direct "actuals") >>
 irule actuals_cons >> metis_tac [known_ok]
QED
Definition edgeD_def:
 edgeD f ps xs why = enc [Sym 39;enc [f;enc ps];enc (prune ps xs);why]
End
Theorem fold_ok:
 LIST_REL holds ps vs ∧ LENGTH ps = LENGTH xs ⇒
 calls ^fo [f;enc xs;enc ps;why] (edgeD f ps xs why)
Proof
 disch_then (mp_tac o MATCH_MP actuals_ok) >> simp [edgeD_def,enc_def] >> step "fold" 1
QED

Theorem widen_none:
 calls ^fo [f;xs;ps;Sym 32] edge ⇒ calls ^wi [f;xs;ps;Sym 0] edge
Proof step "widen" 1
QED
Theorem widen_some:
 calls ^ge [enc qs;ps] rs ∧ calls ^fo [f;xs;rs;Sym 82] edge ⇒
 calls ^wi [f;xs;ps;enc qs] edge
Proof Cases_on ‘qs’ >> simp [enc_def] >> step "widen" 2
QED
Theorem decide_some:
 calls ^mt [f;ps;h] (enc qs) ∧ calls ^fo [f;xs;enc qs;Sym 72] edge ⇒
 calls ^dec [f;xs;ps;h] edge
Proof Cases_on ‘qs’ >> simp [enc_def] >> step "decide" 2
QED
Theorem decide_none:
 calls ^mt [f;ps;h] (Sym 0) ∧ calls ^wh [f;ps;h] z ∧ calls ^wi [f;xs;ps;z] edge ⇒
 calls ^dec [f;xs;ps;h] edge
Proof step "decide" 3
QED
Theorem self_retains[simp]:
 ∀ps. LIST_REL retains ps ps
Proof Induct >> simp []
QED
Theorem decide_ok:
 EVERY (ancestor f ps) h ∧ LIST_REL holds ps ys ∧ LENGTH ps = LENGTH xs ⇒
 ∃rs why. calls ^dec [f;enc xs;enc ps;enc h] (edgeD f rs xs why) ∧
     LIST_REL holds rs ys ∧ LIST_REL retains ps rs ∧ MEM why [Sym 32;Sym 72;Sym 82]
Proof
 strip_tac >>
 mp_tac (Q.SPEC ‘h’ (Q.INST [‘f’|->‘f’,‘ps’|->‘ps’,‘ys’|->‘ys’] matches_ok)) >>
 impl_tac >- simp [] >> strip_tac
 >- (mp_tac (Q.SPEC ‘h’ (Q.INST [‘f’|->‘f’,‘ps’|->‘ps’,‘ys’|->‘ys’] whistle_ok)) >>
     impl_tac >- simp [] >> strip_tac
     >- (qexistsl_tac [‘ps’,‘Sym 32’] >> simp [] >>
         metis_tac [decide_none,widen_none,fold_ok]) >>
     ‘∃rs. calls ^ge [enc qs;enc ps] (enc rs) ∧ LIST_REL holds rs xs' ∧ LIST_REL holds rs ys ∧ LIST_REL retains ps rs’
       by metis_tac [generalization] >>
     qexistsl_tac [‘rs’,‘Sym 82’] >> simp [] >>
     ‘LENGTH rs = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
     metis_tac [decide_none,widen_some,fold_ok]) >>
 qexistsl_tac [‘qs’,‘Sym 72’] >> simp [] >>
 ‘LENGTH qs = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
 metis_tac [decide_some,fold_ok]
QED
val pt=path "pattern";
val sh=path "shapeof";
Theorem pattern_ok:
 ∀xs ps. LIST_REL (λx p. calls ^sh [x] p) xs ps ⇒ calls ^pt [enc xs] (enc ps)
Proof
 Induct >> Cases_on ‘ps’ >> simp [enc_def] >> TRY (direct "pattern" >> NO_TAC) >>
 rpt strip_tac >> first_x_assum (qspec_then ‘t’ mp_tac) >> impl_tac >- simp [] >>
 qpat_x_assum ‘calls _ _ _’ mp_tac >>
 MATCH_MP_TAC (prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac [])) >> step "pattern" 2
QED
Theorem enter_step:
 calls ^pt [xs] ps ∧ calls ^dec [f;xs;ps;Cell k hist] edge ⇒
 calls ^en [f;xs;Cell k hist] edge
Proof step "enter" 2
QED
Theorem enter_ok:
 EVERY (ancestor f ps) (k::h) ∧ LIST_REL holds ps ys ∧
 LIST_REL (λx p. calls ^sh [x] p) xs ps ⇒
 ∃rs why. calls ^en [f;enc xs;enc (k::h)] (edgeD f rs xs why) ∧
     LIST_REL holds rs ys ∧ LIST_REL retains ps rs ∧ MEM why [Sym 32;Sym 72;Sym 82]
Proof
 strip_tac >> ‘LENGTH ps = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
 drule_all decide_ok >> strip_tac >> qexistsl_tac [‘rs’,‘why’] >>
 simp [] >> metis_tac [pattern_ok,enter_step,enc_def]
QED
val _=export_theory();
