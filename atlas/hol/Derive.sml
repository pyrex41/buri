val [vr,ar,br,pr,pp,cp0,ud]=map path ["variable","args","branch","primitive","prim-proof","call-proof","undecided"];
Theorem call_proof:
 emits_args args vs ps h p xs cs ∧ wcalls ^ent [name;xs;h] y ⇒
 emits (Cell (Sym 5) (Cell name args)) vs ps h p y (Cell (Sym 121) cs)
Proof
 simp [emits_args_def,emits_def] >> strip_tac >>
 ‘wcalls ^cp0 [name;Cell xs cs;h] (Cell y (Cell (Sym 121) cs))’ by
 (pop_assum mp_tac >> step "call-proof" 1) >>
 pop_assum mp_tac >> qpat_x_assum ‘wcalls ^ar _ _’ mp_tac >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem op_proof:
 tag ≠ Sym 8 ∧ tag ≠ Sym 42 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 emits_args args vs ps h p xs cs ∧ wcalls ^pr [tag;xs] y ⇒
 emits (Cell tag args) vs ps h p y (Cell tag cs)
Proof
 simp [emits_args_def,emits_def] >> strip_tac >>
 ‘wcalls ^pp [tag;Cell xs cs] (Cell y (Cell tag cs))’ by
 (pop_assum mp_tac >> step "prim-proof" 1) >>
 pop_assum mp_tac >> qpat_x_assum ‘wcalls ^ar _ _’ mp_tac >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Theorem open_proof:
 emits g ns ps h (Cell (Num 0) p) guard gc ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 emits a ns ps h (Cell (Num 1) p) y c ∧
 emits e ns ps h (Cell (Num 2) p) z d ⇒
 emits (enc [Sym 15;g;a;e]) ns ps h p (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d])
Proof
 simp [emits_def,enc_def] >> strip_tac >>
 ‘wcalls ^br [Cell guard gc;a;e;ns;ps;h;p] (Cell (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d]))’ by
  (‘wcalls ^ud [Cell guard gc;Cell y c;Cell z d] (Cell (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d]))’ by direct "undecided" >>
   pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >>
   MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "branch" 3) >>
 pop_assum mp_tac >> qpat_x_assum ‘wcalls _ [g;_;_;_;_] _’ mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "drive" 2
QED
Inductive derives:
[~quote:] derives F (enc [Sym 8;z]) vs ps h (enc [Sym 8;z])
[~variable:] wcalls ^vr [Sym idnum;vs;ps] y ⇒ derives F (Sym idnum) vs ps h y
[~lambda:] derives F e (Cell x vs) (Cell (Sym 9) ps) h y ⇒
 derives F (enc [Sym 42;x;e]) vs ps h (enc [Sym 42;x;y])
[~perform:] derives F e vs ps h y ⇒
 derives F (enc [Sym 43;e]) vs ps h (enc [Sym 43;y])
[~yes:] derives F c vs ps h (enc [Sym 8;Sym 1]) ∧ derives F t vs ps h y ⇒
 derives F (enc [Sym 15;c;t;e]) vs ps h y
[~no:] derives F c vs ps h (enc [Sym 8;Sym 0]) ∧ derives F e vs ps h y ⇒
 derives F (enc [Sym 15;c;t;e]) vs ps h y
[~open:] derives F c vs ps h guard ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 derives F t vs ps h y ∧ derives F e vs ps h z ⇒
 derives F (enc [Sym 15;c;t;e]) vs ps h (enc [Sym 15;guard;y;z])
[~enter:] derives T args vs ps h xs ∧ wcalls ^ent [name;xs;h] y ⇒
 derives F (Cell (Sym 5) (Cell name args)) vs ps h y
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 42 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 derives T args vs ps h xs ∧ wcalls ^pr [tag;xs] y ⇒
 derives F (Cell tag args) vs ps h y
[~nil:] derives T Nil vs ps h Nil
[~cons:] derives F x vs ps h y ∧ derives T args vs ps h xs ⇒
 derives T (Cell x args) vs ps h (Cell y xs)
End
(* Independent syntax-directed judgment. No drive/args/select/finish call in a rule. *)
Inductive valid:
[~quote:] valid F (enc [Sym 8;z]) vs ps h p (enc [Sym 8;z]) (Sym 166)
[~variable:] wcalls ^vr [Sym i;vs;ps] y ⇒ valid F (Sym i) vs ps h p y (Sym 116)
[~lambda:] valid F e (Cell x vs) (Cell (Sym 9) ps) h (Cell (Num 0) p) y c ⇒
 valid F (enc [Sym 42;x;e]) vs ps h p (enc [Sym 42;x;y]) (enc [Sym 173;p;c])
[~perform:] valid F e vs ps h (Cell (Num 0) p) y c ⇒
 valid F (enc [Sym 43;e]) vs ps h p (enc [Sym 43;y]) (enc [Sym 174;c])
[~yes:] valid F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 1]) gc ∧
 valid F t vs ps h (Cell (Num 1) p) y c ⇒
 valid F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 51;gc;c])
[~no:] valid F g vs ps h (Cell (Num 0) p) (enc [Sym 8;Sym 0]) gc ∧
 valid F e vs ps h (Cell (Num 2) p) y c ⇒
 valid F (enc [Sym 15;g;t;e]) vs ps h p y (enc [Sym 52;gc;c])
[~open:] valid F g vs ps h (Cell (Num 0) p) guard gc ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 valid F t vs ps h (Cell (Num 1) p) y c ∧ valid F e vs ps h (Cell (Num 2) p) z d ⇒
 valid F (enc [Sym 15;g;t;e]) vs ps h p (enc [Sym 15;guard;y;z]) (enc [Sym 15;gc;c;d])
[~enter:] valid T args vs ps h p xs cs ∧ wcalls ^ent [name;xs;h] y ⇒
 valid F (Cell (Sym 5) (Cell name args)) vs ps h p y (Cell (Sym 121) cs)
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 42 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 valid T args vs ps h p xs cs ∧ wcalls ^pr [tag;xs] y ⇒
 valid F (Cell tag args) vs ps h p y (Cell tag cs)
[~nil:] valid T Nil vs ps h p Nil Nil
[~cons:] valid F x vs ps h (Cell (Num 0) p) y c ∧ valid T args vs ps h (Cell (Num 1) p) xs cs ⇒
 valid T (Cell x args) vs ps h p (Cell y xs) (Cell c cs)
End
Theorem synthesize:
 ∀m x vs ps h y. derives m x vs ps h y ⇒ ∀p. ∃c. valid m x vs ps h p y c
Proof
 ho_match_mp_tac derives_ind >> rpt conj_tac >>
 MAP_FIRST (fn th => metis_tac [th]) (CONJUNCTS valid_rules)
QED
Theorem replay_valid:
 ∀m x vs ps h p y c. valid m x vs ps h p y c ⇒
 (if m then emits_args else emits) x vs ps h p y c
Proof
 ho_match_mp_tac valid_ind >> simp [] >> rpt strip_tac
 >- (simp [emits_def,enc_def] >> direct "drive")
 >- (pop_assum mp_tac >> simp [emits_def] >> step "drive" 1)
 >- metis_tac [lam_proof]
 >- metis_tac [effect_proof]
 >- metis_tac [yes_proof]
 >- metis_tac [no_proof]
 >- metis_tac [open_proof]
 >- metis_tac [call_proof]
 >- metis_tac [op_proof]
 >- metis_tac [nil_proof]
 >> metis_tac [cons_proof]
QED
Inductive planned:
[~here:] parametersD vs pats dyn ∧ derives F e vs pats hist body ⇒
 planned (rowD name vs e::p) (enc [name;pats]) hist dyn body
[~later:] name ≠ other ∧ planned p (enc [name;pats]) hist dyn body ⇒
 planned (rowD other vs e::p) (enc [name;pats]) hist dyn body
End
Inductive justified:
[~here:] parametersD vs pats dyn ∧ valid F e vs pats hist (enc [name]) body c ⇒
 justified (rowD name vs e::p) (enc [name;pats]) hist dyn body c
[~later:] name ≠ other ∧ justified p (enc [name;pats]) hist dyn body c ⇒
 justified (rowD other vs e::p) (enc [name;pats]) hist dyn body c
End
Theorem produce_row:
 ∀p k h dyn body. planned p k h dyn body ⇒ ∃c. justified p k h dyn body c
Proof
 ho_match_mp_tac planned_ind >> rpt strip_tac
 >- metis_tac [synthesize,justified_here]
 >> metis_tac [justified_later]
QED
Theorem execute_row:
 ∀p k h dyn body c. justified p k h dyn body c ⇒
 wcalls ^sl [enc p;k;h] (item k dyn body c)
Proof
 ho_match_mp_tac justified_ind >> rpt strip_tac
 >- (drule replay_valid >> simp [] >> strip_tac >>
     PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >>
     metis_tac [select_certified,enc_def])
 >> pop_assum mp_tac >> simp [rowD_def,enc_def] >> step "select" 1
QED
Theorem exact_row:
 planned p k h dyn body ⇒
 ∃c. justified p k h dyn body c ∧
     ∀z. wcalls ^sl [enc p;k;h] z ⇔ z = item k dyn body c
Proof metis_tac [produce_row,execute_row,w_unique_call]
QED
open pred_setTheory;
Definition history_def:
 history p k h = if LENGTH h < LENGTH p then Cell k (enc h) else Nil
End
Theorem proof_producing_graph:
 closed next a ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ∧
 (∀k h. (k,h) ∈ a ⇒ planned p k (history p k h) (f k h) (g k h) ∧ scan F (g k h) (next k h)) ⇒
 ∃d out. (∀z. wcalls ^mn [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs d out]) ∧
 (∀k h. (k,h) ∈ a ⇒ justified p k (history p k h) (f k h) (g k h) (d k h)) ∧
 set out ⊆ a ∧ ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (next k h) ⊆ set (MAP FST out)
Proof
 strip_tac >>
 ‘∀k h. ∃c. (k,h) ∈ a ⇒ justified p k (history p k h) (f k h) (g k h) c’ by
   (rpt gen_tac >> Cases_on ‘(k,h) ∈ a’ >> simp [] >> metis_tac [produce_row]) >>
 pop_assum (strip_assume_tac o SIMP_RULE std_ss [SKOLEM_THM]) >>
 ‘w_local_steps p next a f g f'’ by
   (fs [w_local_steps_def,history_def] >> metis_tac [execute_row]) >>
 qexists_tac ‘f'’ >> drule_all online_bundle >> metis_tac []
QED
Theorem variable_valid:
 binding (Sym i) ns ps v ⇒ valid F (Sym i) ns ps h p v (Sym 116)
Proof metis_tac [wlookup_run,valid_variable]
QED
Theorem invoke_valid:
 valid F (Sym x) ns ps h (Cell (Num 0) p) (Sym x) cx ∧
 valid F a ns ps h (Cell (Num 0) (Cell (Num 1) p)) y c ⇒
 valid F (enc [Sym 126;Sym x;a]) ns ps h p (enc [Sym 126;Sym x;y]) (enc [Sym 126;cx;c])
Proof
 strip_tac >>
 ‘wcalls ^pr [Sym 126;enc [Sym x;y]] (enc [Sym 126;Sym x;y])’ by
  (‘wcalls ^kn [Sym x] (Sym 0)’ by direct "known" >>
    pop_assum mp_tac >> simp [enc_def] >> step "primitive" 1) >>
 fs [enc_def] >> irule valid_prim >> simp [] >> qexists_tac ‘Cell (Sym x) (Cell y Nil)’ >>
 simp [] >> irule valid_cons >> simp [] >> irule valid_cons >> simp [valid_nil]
QED
Theorem syntax_valid:
 ∀vs a. fragment vs a ⇒ ∀ns ps p. bound vs ns ps ⇒
 valid F (pack a) ns ps h p (pack (erase a)) (evidence a p)
Proof
 ho_match_mp_tac fragment_ind >>
 simp [pack_def,erase_def,opTag_def,evidence_def,enc_def] >> rpt strip_tac
 >- metis_tac [variable_valid,bound_def]
 >- (irule (REWRITE_RULE [enc_def] valid_perform) >> metis_tac [])
 >- (irule (REWRITE_RULE [enc_def] invoke_valid) >> metis_tac [variable_valid,bound_def])
 >- (irule (REWRITE_RULE [enc_def] valid_yes) >> fs [bound_def,enc_def] >>
     metis_tac [variable_valid])
 >> irule (REWRITE_RULE [enc_def] valid_lambda) >> metis_tac [extend_bound]
QED
Theorem source_certificate:
 fragment [36] a ⇒
 valid F (pack a) (paramsD [113;36]) (enc [enc [Sym 8;Sym 1];Sym 9])
   (enc [rootKey (Sym 1)]) (enc [Sym 2]) (pack (erase a)) (evidence a (enc [Sym 2])) ∧
 (∀g. wcalls ^mn [enc (inputD a);Sym 1] g ⇔ g = issued a) ∧
 linked (graphD a) 0 (afterD a) ∧
 (∀v ks out.
  replay (beforeD a) (λk. entryK (beforeD a) 2 [Sym 1;v] k initial) ks out ⇔
  replay (decodeK (afterD a)) (λk. entryK (decodeK (afterD a)) 0 [v] k initial) ks out)
Proof
 strip_tac >> conj_tac >- metis_tac [syntax_valid,start_bound] >>
 irule certified_generation >> simp []
QED
