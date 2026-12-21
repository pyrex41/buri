open ActiveKeysTheory ActiveSearchTheory DerivationsTheory IssuedTheory WorkProofTheory;
val [sh,mat,pr,proj,un,bi,sm,ar]=map path ["shapeof","material","primitive","project","unary","binary","small","arithmetic"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Definition scanned_def:
 scanned m okey e ⇔ ∃ks. scan m e ks ∧ EVERY okey ks
End
Theorem scan_list:
 ∀xs. EVERY (scanned F okey) xs ⇒ scanned T okey (enc xs)
Proof
 Induct >> simp [scanned_def,enc_def] >> rpt strip_tac >> fs [scanned_def] >> metis_tac [scan_nil,scan_cons,EVERY_APPEND,EVERY_DEF]
QED
Theorem scan_op:
 t ≠ Sym 8 ∧ t ≠ Sym 38 ∧ t ≠ Sym 39 ∧ EVERY (scanned F okey) xs ⇒
 scanned F okey (Cell t (enc xs))
Proof
 strip_tac >> drule scan_list >> simp [scanned_def] >> metis_tac [scan_compound]
QED
Definition plain_def:
 plain x ⇔ (∃i. x = Sym i) ∨ (∃tag xs. x = Cell tag xs ∧ tag ≠ Sym 8 ∧ tag ≠ Sym 38)
End
Definition vw_def:
 vw a b z = enc [Sym 38;shapeD a b;z]
End
Definition tidy_def:
 tidy okey x ⇔ scanned F okey x ∧
 (∃p v. wcalls ^sh [x] p ∧ holds p v) ∧
 (plain x ∨ (∃v. x = quoteD v) ∨ (∃a b z u v. x = vw a b z ∧ holds a u ∧ holds b v ∧ scanned F okey z))
End
Theorem tidy_sym:
 tidy okey (Sym i)
Proof
 simp [tidy_def,plain_def,scanned_def] >> conj_tac
 >- metis_tac [scan_atom,EVERY_DEF] >>
 qexistsl_tac [‘Sym 9’,‘Nil’] >> simp [holds_any] >> direct "shapeof"
QED
Theorem tidy_quote:
 tidy okey (quoteD v)
Proof
 simp [tidy_def,scanned_def] >> conj_tac
 >- (simp [quoteD_def] >> metis_tac [scan_quote,EVERY_DEF]) >>
 reverse conj_tac >- metis_tac [] >> qexistsl_tac [‘quoteD v’,‘v’] >> conj_tac >- (simp [quoteD_def] >> direct "shapeof") >> simp [holds_literal]
QED
Theorem tidy_other:
 t ≠ Sym 8 ∧ t ≠ Sym 38 ∧ t ≠ Sym 7 ∧ scanned F okey (Cell t xs) ⇒ tidy okey (Cell t xs)
Proof
 simp [tidy_def,plain_def] >> rpt strip_tac >> qexistsl_tac [‘Sym 9’,‘Nil’] >>
 simp [holds_any] >> direct "shapeof"
QED
Theorem tidy_view:
 holds a u ∧ holds b v ∧ scanned F okey z ⇒ tidy okey (vw a b z)
Proof
 strip_tac >> simp [tidy_def] >> rpt conj_tac
 >- (fs [scanned_def,vw_def,enc_def] >> metis_tac [scan_view])
 >- (qexistsl_tac [‘shapeD a b’,‘Cell u v’] >> simp [holds_pair,vw_def] >> direct "shapeof")
 >> metis_tac []
QED
Theorem tidy_parts:
 tidy okey x ⇒ scanned F okey x ∧ ∃p v. wcalls ^sh [x] p ∧ holds p v
Proof simp [tidy_def]
QED
Theorem tidy_cons:
 tidy okey x ∧ tidy okey y ⇒ tidy okey (enc [Sym 7;x;y])
Proof
 disch_then (mp_tac o MATCH_MP (prove(“tidy okey x ∧ tidy okey y ⇒
 scanned F okey x ∧ scanned F okey y ∧ ∃a pat u v.
 wcalls ^sh [x] a ∧ wcalls ^sh [y] pat ∧ holds a u ∧ holds pat v”,metis_tac [tidy_parts]))) >>
 strip_tac >> PURE_ONCE_REWRITE_TAC [tidy_def] >> rpt conj_tac
 >- (mp_tac (Q.INST [‘t’|->‘Sym 7’,‘xs’|->‘[x;y]’,‘okey’|->‘okey’] scan_op) >> simp [enc_def])
 >- (qexistsl_tac [‘shapeD a pat’,‘Cell u v’] >> simp [holds_pair] >>
     qpat_x_assum ‘wcalls _ [y] _’ mp_tac >> qpat_x_assum ‘wcalls _ [x] _’ mp_tac >>
     simp [shapeD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "shapeof" 2)
 >> simp [enc_def,plain_def]
QED

