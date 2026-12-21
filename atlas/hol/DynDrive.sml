val pr = path "primitive";
Theorem dynamic_operator:
 calls ^pr [Sym 126;Cell (Sym x) tail] (Cell (Sym 126) (Cell (Sym x) tail))
Proof
 ‘calls ^kn [Sym x] (Sym 0)’ by direct "known" >>
 pop_assum mp_tac >> step "primitive" 1
QED
Theorem drive_invoke:
 driving F (Sym x) ns ps h (Sym x) ∧ driving F e ns ps h d ⇒
 driving F (enc [Sym 126;Sym x;e]) ns ps h (enc [Sym 126;Sym x;d])
Proof
 simp [enc_def] >> strip_tac >> irule driving_prim >> simp [] >>
 qexists_tac ‘Cell (Sym x) (Cell d Nil)’ >> simp [dynamic_operator] >>
 irule driving_cons >> simp [] >> irule driving_cons >> simp [driving_nil]
QED
