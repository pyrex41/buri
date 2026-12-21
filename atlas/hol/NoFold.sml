open ActiveKeysTheory NumbersTheory PrimitivesTheory ReadyTheory;
val [sm,ar,bi,pr]=map path ["small","arithmetic","binary","primitive"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem keep_arith:
 k = Sym 126 ∨ k = Sym 134 ⇒
 wcalls ^ar [k;a;z;xs] (Cell k xs)
Proof rw [] >> direct "arithmetic"
QED
Theorem keep_binary:
 k = Sym 126 ∨ k = Sym 134 ⇒
 wcalls ^bi [k;a;z;xs] (Cell k xs)
Proof
 strip_tac >> gvs [] >>
 Cases_on ‘smallD a’ >> Cases_on ‘smallD z’ >>
 TRY (mp_tac (Q.INST [‘a’|->‘z’] small_run) >> mp_tac small_run >>
     simp [truth_def] >> MATCH_MP_TAC joinImp >> step "binary" 2 >> NO_TAC) >>
 TRY (mp_tac small_run >> simp [truth_def] >> step "binary" 1 >> NO_TAC) >>
 FIRST (map (fn k =>
 (mp_tac (Q.INST [‘k’|->k,‘a’|->‘a’,‘z’|->‘z’,‘xs’|->‘xs’] keep_arith) >>
 mp_tac (Q.INST [‘a’|->‘z’] small_run) >> mp_tac small_run >>
 simp [truth_def] >> MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "binary" 3 >> NO_TAC)) [‘Sym 126’,‘Sym 134’])
QED
Definition regular_def:
 regular v ⇔ plain v ∨ ∃a. v = quoteD a
End
Theorem keep_primitive:
 (k = Sym 126 ∨ k = Sym 134) ∧ regular v ∧ regular w ⇒
 wcalls ^pr [k;Cell v (Cell w Nil)] (Cell k (Cell v (Cell w Nil)))
Proof
 simp [regular_def] >> strip_tac >> gvs [] >>
 TRY (irule plain_call >> simp [] >> NO_TAC) >>
 TRY (irule (REWRITE_RULE [enc_def] dynamic_call) >> irule known_other >> simp [] >> NO_TAC) >>
 irule (REWRITE_RULE [enc_def] binary_call) >> irule keep_binary >> simp []
QED
