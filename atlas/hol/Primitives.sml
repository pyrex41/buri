open ActiveKeysTheory ReadyTheory ProjectionTheory NumbersTheory FoldTotalTheory;
val [un,bi,pr,pj]=map path ["unary","binary","primitive","project"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem known_lit:
 wcalls ^kn [quoteD a] (Sym 1)
Proof simp [quoteD_def] >> direct "known"
QED
Theorem known_other:
 (plain x ∨ (∃a c z. x = vw a c z)) ⇒ wcalls ^kn [x] (Sym 0)
Proof rw [plain_def,vw_def,enc_def] >> direct "known"
QED
Theorem unary_call:
 wcalls ^un [opn;a;enc [quoteD a]] y ⇒ wcalls ^pr [opn;enc [quoteD a]] y
Proof
 mp_tac known_lit >> simp [quoteD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "primitive" 2
QED
Theorem binary_call:
 wcalls ^bi [opn;a;z;enc [quoteD a;quoteD z]] y ⇒ wcalls ^pr [opn;enc [quoteD a;quoteD z]] y
Proof
 mp_tac known_lit >> mp_tac (Q.INST [‘a’|->‘z’] known_lit) >>
 simp [quoteD_def,enc_def] >> MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "primitive" 3
QED
Theorem dynamic_call:
 wcalls ^kn [z] (Sym 0) ⇒ wcalls ^pr [opn;enc [quoteD a;z]] (Cell opn (enc [quoteD a;z]))
Proof mp_tac known_lit >> simp [quoteD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "primitive" 2
QED
Theorem plain_call:
 plain x ⇒ wcalls ^pr [opn;Cell x rest] (Cell opn (Cell x rest))
Proof
 strip_tac >>
 ‘wcalls ^kn [x] (Sym 0)’ by metis_tac [known_other] >>
 pop_assum mp_tac >> fs [plain_def] >> gvs [] >> step "primitive" 1
QED
Theorem view_call:
 wcalls ^pj [opn;vw a c z;Cell (vw a c z) rest] y ⇒ wcalls ^pr [opn;Cell (vw a c z) rest] y
Proof simp [vw_def,enc_def] >> step "primitive" 1
QED
Theorem folded_tidy:
 folded e y ∧ tidy okey e ⇒ tidy okey y
Proof metis_tac [folded_def,tidy_quote]
QED
Theorem split_tidy:
 tidy okey x ⇒ plain x ∨ (∃v. x = quoteD v) ∨
 (∃a c z u v. x = vw a c z ∧ holds a u ∧ holds c v ∧ scanned F okey z)
Proof simp [tidy_def]
QED
Theorem literal_head:
 (rest = [] ∨ (∃z. rest = [z] ∧ tidy okey z)) ∧ tidy okey (Cell opn (enc (quoteD a::rest))) ⇒
 ∃y. wcalls ^pr [opn;enc (quoteD a::rest)] y ∧ tidy okey y
Proof
 strip_tac >> gvs []
 >- metis_tac [unary_ok,unary_call,folded_tidy] >>
 qpat_x_assum ‘tidy okey z’ (strip_assume_tac o MATCH_MP split_tidy)
 >- metis_tac [known_other,dynamic_call]
 >- (gvs [] >> metis_tac [binary_ok,binary_call,folded_tidy])
 >> metis_tac [known_other,dynamic_call]
QED
Theorem head_total:
 (t = [] ∨ (∃z. t = [z] ∧ tidy okey z)) ⇒ tidy okey h ⇒
 tidy okey (Cell opn (enc (h::t))) ⇒
 ∃y. wcalls ^pr [opn;enc (h::t)] y ∧ tidy okey y
Proof
 disch_tac >> disch_tac >> disch_tac >>
 qpat_x_assum ‘tidy okey h’ (strip_assume_tac o MATCH_MP split_tidy)
 >- (gvs [enc_def] >> metis_tac [plain_call])
 >- (gvs [] >> metis_tac [literal_head])
 >> gvs [enc_def] >> metis_tac [view_call,project_total]
QED

Theorem primitive_total:
 (LENGTH xs = 1 ∨ LENGTH xs = 2) ∧ (opn = Sym 7 ⇒ LENGTH xs = 2) ∧
 opn ≠ Sym 8 ∧ opn ≠ Sym 38 ∧ opn ≠ Sym 39 ∧ EVERY (tidy okey) xs ⇒
 ∃y. wcalls ^pr [opn;enc xs] y ∧ tidy okey y
Proof
 disch_tac >>
 ‘tidy okey (Cell opn (enc xs))’ by
 (Cases_on ‘opn = Sym 7’ >-
   (Cases_on ‘xs’ >> fs [] >> Cases_on ‘t’ >> gvs [enc_def,REWRITE_RULE [enc_def] tidy_cons])
  >> irule ordinary >> fs []) >>
 Cases_on ‘xs’ >> fs [] >> gvs [] >> irule head_total >> simp [] >>
 Cases_on ‘t’ >> gvs []
QED

