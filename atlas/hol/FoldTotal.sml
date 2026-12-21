open NumbersTheory ReadyTheory ActiveKeysTheory;
val [sm,ar,bi,un]=map path ["small","arithmetic","binary","unary"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem binary_ok:
 ∃y. wcalls ^bi [opn;a;z;xs] y ∧ folded (Cell opn xs) y
Proof
 Cases_on ‘opn = Sym 7’
 >- (qexists_tac ‘quoteD (Cell a z)’ >> simp [folded_def,quoteD_def] >> direct "binary") >>
 Cases_on ‘opn = Sym 17’
 >- (qexists_tac ‘quoteD (truth (a=z))’ >> simp [folded_def,quoteD_def,truth_def] >> direct "binary") >>
 Cases_on ‘smallD a’
 >- (Cases_on ‘smallD z’
     >- (‘∃i j. a = Num i ∧ z = Num j ∧ tiny i ∧ tiny j’ by
         (Cases_on ‘a’ >> Cases_on ‘z’ >> fs [smallD_def]) >>
         gvs [] >>
         mp_tac (Q.INST [‘opn’|->‘opn’,‘xs’|->‘xs’,‘i’|->‘i’,‘j’|->‘j’] arith_ok) >>
         simp [] >> strip_tac >> qexists_tac ‘y’ >> simp [] >>
         ‘wcalls ^sm [Num i] (Sym 1) ∧ wcalls ^sm [Num j] (Sym 1)’ by
           (mp_tac (Q.INST [‘a’|->‘Num i’] small_run) >> mp_tac (Q.INST [‘a’|->‘Num j’] small_run) >> simp [truth_def]) >>
         qpat_x_assum ‘wcalls ^sm [Num i] _’ mp_tac >> qpat_x_assum ‘wcalls ^sm [Num j] _’ mp_tac >> qpat_x_assum ‘wcalls ^ar _ _’ mp_tac >>
         MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "binary" 3) >>
     qexists_tac ‘Cell opn xs’ >> simp [folded_def] >>
     mp_tac (Q.INST [‘a’|->‘z’] small_run) >> mp_tac small_run >>
     simp [truth_def] >> MATCH_MP_TAC joinImp >> step "binary" 2) >>
 qexists_tac ‘Cell opn xs’ >> simp [folded_def] >> mp_tac small_run >> simp [truth_def] >> step "binary" 1
QED
Theorem unary_ok:
 ∃y. wcalls ^un [opn;a;xs] y ∧ folded (Cell opn xs) y
Proof
 Cases_on ‘opn = Sym 23’
 >- (qexists_tac ‘Cell opn xs’ >> simp [folded_def] >> direct "unary") >>
 Cases_on ‘opn = Sym 58’
 >- (Cases_on ‘a’ >> FIRST (map (fn q=> qexists_tac q >> simp [folded_def,quoteD_def] >>
      direct "unary" >> NO_TAC) [‘quoteD (Sym 0)’,‘quoteD (Sym 1)’])) >>
 Cases_on ‘opn = Sym 37’
 >- (Cases_on ‘a’ >> FIRST (map (fn q=> qexists_tac q >> simp [folded_def,quoteD_def] >>
      direct "unary" >> NO_TAC) [‘quoteD (Sym 0)’,‘quoteD (Sym 1)’])) >>
 Cases_on ‘a’ >> TRY (qexists_tac ‘Cell opn xs’ >> simp [folded_def] >> direct "unary" >> NO_TAC) >>
 rename1 ‘Cell l r’ >> qexists_tac ‘quoteD (if opn = Sym 19 then l else r)’ >>
 Cases_on ‘opn = Sym 19’ >> simp [folded_def,quoteD_def] >> direct "unary"
QED


