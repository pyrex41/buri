(* Syntax-directed derivations for the actual drive/args/branch functions.
   Only leaves delegate to the data-dependent primitives. *)
val [vr,ar,br,pr] = map path ["variable","args","branch","primitive"];
Theorem yes_branch:
 calls ^dr [t;vs;ps;h] y ⇒ calls ^br [enc [Sym 8;Sym 1];t;e;vs;ps;h] y
Proof simp [enc_def] >> step "branch" 1
QED
Theorem no_branch:
 calls ^dr [e;vs;ps;h] y ⇒ calls ^br [enc [Sym 8;Sym 0];t;e;vs;ps;h] y
Proof simp [enc_def] >> step "branch" 1
QED
Theorem open_branch:
 g ≠ enc [Sym 8;Sym 1] ∧ g ≠ enc [Sym 8;Sym 0] ∧
 calls ^dr [t;vs;ps;h] y ∧ calls ^dr [e;vs;ps;h] z ⇒
 calls ^br [g;t;e;vs;ps;h] (enc [Sym 15;g;y;z])
Proof simp [enc_def] >> step "branch" 2
QED
Inductive driving:
[~quote:] driving F (enc [Sym 8;z]) vs ps h (enc [Sym 8;z])
[~variable:] calls ^vr [Sym idnum;vs;ps] y ⇒ driving F (Sym idnum) vs ps h y
[~lambda:] driving F e (Cell x vs) (Cell (Sym 9) ps) h y ⇒
 driving F (enc [Sym 42;x;e]) vs ps h (enc [Sym 42;x;y])
[~perform:] driving F e vs ps h y ⇒
 driving F (enc [Sym 43;e]) vs ps h (enc [Sym 43;y])
[~yes:] driving F c vs ps h (enc [Sym 8;Sym 1]) ∧ driving F t vs ps h y ⇒
 driving F (enc [Sym 15;c;t;e]) vs ps h y
[~no:] driving F c vs ps h (enc [Sym 8;Sym 0]) ∧ driving F e vs ps h y ⇒
 driving F (enc [Sym 15;c;t;e]) vs ps h y
[~open:] driving F c vs ps h guard ∧
 guard ≠ enc [Sym 8;Sym 1] ∧ guard ≠ enc [Sym 8;Sym 0] ∧
 driving F t vs ps h y ∧ driving F e vs ps h z ⇒
 driving F (enc [Sym 15;c;t;e]) vs ps h (enc [Sym 15;guard;y;z])
[~enter:] driving T args vs ps h xs ∧ calls ^ent [name;xs;h] y ⇒
 driving F (Cell (Sym 5) (Cell name args)) vs ps h y
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 42 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 driving T args vs ps h xs ∧ calls ^pr [tag;xs] y ⇒
 driving F (Cell tag args) vs ps h y
[~nil:] driving T Nil vs ps h Nil
[~cons:] driving F x vs ps h y ∧ driving T args vs ps h xs ⇒
 driving T (Cell x args) vs ps h (Cell y xs)
End
Theorem branch_run:
 calls ^dr [c;vs;ps;h] guard ∧ calls ^br [guard;t;e;vs;ps;h] y ⇒
 calls ^dr [enc [Sym 15;c;t;e];vs;ps;h] y
Proof simp [enc_def] >> step "drive" 2
QED
val twoCalls = pop_assum mp_tac >> pop_assum mp_tac >> MATCH_MP_TAC joinImp;
Theorem driving_run:
 ∀mode x vs ps h y. driving mode x vs ps h y ⇒
 calls (if mode then ^ar else ^dr) [x;vs;ps;h] y
Proof
 ho_match_mp_tac driving_ind >> simp [] >> rpt strip_tac
 >- (simp [enc_def] >> direct "drive")
 >- (pop_assum mp_tac >> step "drive" 1)
 >- (pop_assum mp_tac >> simp [enc_def] >> step "drive" 1)
 >- (pop_assum mp_tac >> simp [enc_def] >> step "drive" 1)
 >- metis_tac [branch_run,yes_branch]
 >- metis_tac [branch_run,no_branch]
 >- metis_tac [branch_run,open_branch]
 >- (twoCalls >> step "drive" 2)
 >- (twoCalls >> step "drive" 2)
 >- direct "args" >>
 twoCalls >> step "args" 2
QED
Theorem dynamic_enter:
 driving T args vs ps Nil (enc xs) ⇒
 driving F (Cell (Sym 5) (Cell name args)) vs ps Nil
 (enc [Sym 39;canonical name (LENGTH xs);enc xs;Sym 82])
Proof metis_tac [driving_enter,frontier]
QED
Inductive selects:
[~found:] parametersD vs pats dyn ∧ driving F e vs pats hist body ⇒
 selects (rowD name vs e::p) (enc [name;pats]) hist dyn body
[~later:] name ≠ other ∧ selects p (enc [name;pats]) hist dyn body ⇒
 selects (rowD other vs e::p) (enc [name;pats]) hist dyn body
End
Theorem select_run:
 ∀p k hist dyn body. selects p k hist dyn body ⇒
 calls ^sl [enc p;k;hist] (rowD k dyn body)
Proof
 ho_match_mp_tac selects_ind >> rpt strip_tac
 >- (imp_res_tac parameter_run >> imp_res_tac driving_run >> pop_assum mp_tac >> pop_assum mp_tac >>
     simp [rowD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "select" 2) >>
 pop_assum mp_tac >> simp [rowD_def,enc_def] >> step "select" 1
QED
Theorem driver:
 closed next a ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ∧
 (∀k h. (k,h) ∈ a ⇒
   selects p k (if LENGTH h < LENGTH p then Cell k (enc h) else Nil) (f k h) (g k h) ∧
   scan F (g k h) (next k h)) ⇒
 ∃out. generated p s next f g out
Proof
 strip_tac >> ‘local_steps p next a f g’ by
 (rw [local_steps_def] >> metis_tac [select_run,collect_run]) >>
 metis_tac [online_termination]
QED




(* Arbitrarily deep lexical lookup, including shadowing. *)
val materialPath=path "material";
Inductive binding:
[~static:] binding x (Cell x vs) (Cell (enc [Sym 8;z]) ps) (enc [Sym 8;z])
[~dynamic:] binding x (Cell x vs) (Cell (Sym 9) ps) x
[~shape:] binding x (Cell x vs) (Cell (Cell (Sym 86) data) ps)
                (enc [Sym 38;Cell (Sym 86) data;x])
[~skip:] x ≠ other ∧ binding x vs ps value ⇒
 binding x (Cell other vs) (Cell pat ps) value
End
Theorem lookup_run:
 ∀vs ps value. binding x vs ps value ⇒ calls ^vr [x;vs;ps] value
Proof
 ho_match_mp_tac binding_ind >> rpt strip_tac
 >- (‘calls ^materialPath [enc [Sym 8;z];x] (enc [Sym 8;z])’ by
     (simp [enc_def] >> direct "material") >> pop_assum mp_tac >> simp [enc_def] >> step "variable" 1)
 >- (‘calls ^materialPath [Sym 9;x] x’ by direct "material" >>
     pop_assum mp_tac >> simp [enc_def] >> step "variable" 1)
 >- (‘calls ^materialPath [Cell (Sym 86) data;x] (enc [Sym 38;Cell (Sym 86) data;x])’
     by (simp [enc_def] >> direct "material") >> pop_assum mp_tac >> simp [enc_def] >> step "variable" 1) >>
 pop_assum mp_tac >> simp [enc_def] >> step "variable" 1
QED
Theorem drive_lookup:
 binding (Sym i) vs ps value ⇒ driving F (Sym i) vs ps hist value
Proof metis_tac [lookup_run,driving_variable]
QED
