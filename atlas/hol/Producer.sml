Definition emits_def:
 emits a ns ps h p y c ⇔ wcalls ^dr [a;ns;ps;h;p] (Cell y c)
End
Theorem var_proof:
 binding (Sym i) ns ps v ⇒ emits (Sym i) ns ps h p v (Sym 116)
Proof
 simp [emits_def] >> disch_then (mp_tac o MATCH_MP wlookup_run) >> step "drive" 1
QED
val [ab,eff,ch,sib,pp]=map path ["abstraction","effect-proof","chosen","sibling","prim-proof"];
Theorem lam_proof:
 emits e (Cell x ns) (Cell (Sym 9) ps) h (Cell (Num 0) p) y c ⇒
 emits (enc [Sym 42;x;e]) ns ps h p (enc [Sym 42;x;y]) (enc [Sym 173;p;c])
Proof
 simp [emits_def,enc_def] >>
 ‘wcalls ^ab [x;p;Cell y c] (Cell (enc [Sym 42;x;y]) (enc [Sym 173;p;c]))’ by direct "abstraction" >>
 pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem effect_proof:
 emits e ns ps h (Cell (Num 0) p) y c ⇒
 emits (enc [Sym 43;e]) ns ps h p (enc [Sym 43;y]) (enc [Sym 174;c])
Proof
 simp [emits_def,enc_def] >>
 ‘wcalls ^eff [Cell y c] (Cell (enc [Sym 43;y]) (enc [Sym 174;c]))’ by direct "effect-proof" >>
 pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem yes_proof:
 emits g ns ps h (Cell (Num 0) p) (enc [Sym 8;Sym 1]) gc ∧
 emits a ns ps h (Cell (Num 1) p) y c ⇒
 emits (enc [Sym 15;g;a;dead]) ns ps h p y (enc [Sym 51;gc;c])
Proof
 simp [emits_def,enc_def] >> strip_tac >>
 ‘wcalls ^br [Cell (enc [Sym 8;Sym 1]) gc;a;dead;ns;ps;h;p] (Cell y (enc [Sym 51;gc;c]))’ by
  (‘wcalls ^ch [Sym 51;gc;Cell y c] (Cell y (enc [Sym 51;gc;c]))’ by direct "chosen" >>
   pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "branch" 2) >>
 pop_assum mp_tac >> qpat_x_assum ‘wcalls _ [g;_;_;_;_] _’ mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Definition emits_args_def:
 emits_args a ns ps h p y c ⇔ wcalls ^ar [a;ns;ps;h;p] (Cell y c)
End
Theorem nil_proof:
 emits_args Nil ns ps h p Nil Nil
Proof simp [emits_args_def] >> direct "args"
QED
Theorem cons_proof:
 emits a ns ps h (Cell (Num 0) p) y c ∧
 emits_args rest ns ps h (Cell (Num 1) p) ys cs ⇒
 emits_args (Cell a rest) ns ps h p (Cell y ys) (Cell c cs)
Proof
 simp [emits_def,emits_args_def] >>
 ‘wcalls ^sib [Cell y c;Cell ys cs] (Cell (Cell y ys) (Cell c cs))’ by direct "sibling" >>
 pop_assum mp_tac >> MATCH_MP_TAC joinImp >> step "args" 3
QED
Theorem invoke_proof:
 emits (Sym x) ns ps h (Cell (Num 0) p) (Sym x) cx ∧
 emits a ns ps h (Cell (Num 0) (Cell (Num 1) p)) y c ⇒
 emits (enc [Sym 126;Sym x;a]) ns ps h p (enc [Sym 126;Sym x;y]) (enc [Sym 126;cx;c])
Proof
 strip_tac >>
 ‘emits_args (enc [Sym x;a]) ns ps h p (enc [Sym x;y]) (enc [cx;c])’ by
  (simp [enc_def] >> irule cons_proof >> simp [] >> irule cons_proof >> simp [nil_proof]) >>
 ‘wcalls ^pr [Sym 126;enc [Sym x;y]] (enc [Sym 126;Sym x;y])’ by
  (‘wcalls ^kn [Sym x] (Sym 0)’ by direct "known" >>
    pop_assum mp_tac >> simp [enc_def] >> step "primitive" 1) >>
 ‘wcalls ^pp [Sym 126;Cell (enc [Sym x;y]) (enc [cx;c])] (Cell (enc [Sym 126;Sym x;y]) (enc [Sym 126;cx;c]))’ by
  (pop_assum mp_tac >> simp [enc_def] >> step "prim-proof" 1) >>
 pop_assum mp_tac >> qpat_x_assum ‘emits_args _ _ _ _ _ _ _’ mp_tac >>
 simp [emits_def,emits_args_def,enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Definition evidence_def:
 (evidence (Var x) p = Sym 116) ∧
 (evidence (Prim PerformK (More a (Lit Nil))) p =
    enc [Sym 174;evidence a (Cell (Num 0) p)]) ∧
 (evidence (Lam i (SOME x) a) p =
    enc [Sym 173;p;evidence a (Cell (Num 0) p)]) ∧
 (evidence (IfK g a dead) p =
    enc [Sym 51;Sym 116;evidence a (Cell (Num 1) p)]) ∧
 (evidence (Invoke f (More a (Lit Nil))) p =
    enc [Sym 126;Sym 116;evidence a (Cell (Num 0) (Cell (Num 1) p))]) ∧
 (evidence _ p = Nil)
End
Theorem drive_by_construction:
 ∀vs a. fragment vs a ⇒ ∀ns ps p. bound vs ns ps ⇒
 emits (pack a) ns ps h p (pack (erase a)) (evidence a p)
Proof
 ho_match_mp_tac fragment_ind >>
 simp [pack_def,erase_def,opTag_def,evidence_def,enc_def] >> rpt strip_tac
 >- metis_tac [var_proof,bound_def]
 >- (irule (REWRITE_RULE [enc_def] effect_proof) >> metis_tac [])
 >- (irule (REWRITE_RULE [enc_def] invoke_proof) >> metis_tac [var_proof,bound_def])
 >- (irule (REWRITE_RULE [enc_def] yes_proof) >> fs [bound_def,enc_def] >>
     metis_tac [var_proof])
 >> irule (REWRITE_RULE [enc_def] lam_proof) >> metis_tac [extend_bound]
QED
