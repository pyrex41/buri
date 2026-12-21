open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory AgendaTheory RawTheory
 KeysTheory SearchTheory KeySoundTheory;
val _=new_theory "Productive";
Inductive safe:
[~quote:] safe F (enc [Sym 8;z]) vs ps h
[~variable:] binding (Sym i) vs ps v ⇒ safe F (Sym i) vs ps h
[~lambda:] safe F e (Cell x vs) (Cell (Sym 9) ps) h ⇒ safe F (enc [Sym 42;x;e]) vs ps h
[~perform:] safe F e vs ps h ⇒ safe F (enc [Sym 43;e]) vs ps h
[~branch:] safe F c vs ps h ∧ safe F t vs ps h ∧ safe F e vs ps h ⇒
 safe F (enc [Sym 15;c;t;e]) vs ps h
[~frontier:] safe T args vs ps [] ⇒ safe F (Cell (Sym 5) (Cell name args)) vs ps []
[~enter:] safe T args vs ps h ∧
 (∀xs. driving T args vs ps (enc h) (enc xs) ⇒
   ∃qs seed. eligible name qs xs h ∧ LIST_REL holds qs seed) ⇒
 safe F (Cell (Sym 5) (Cell name args)) vs ps h
[~prim:] tag ≠ Sym 8 ∧ tag ≠ Sym 42 ∧ tag ≠ Sym 43 ∧ tag ≠ Sym 15 ∧ tag ≠ Sym 5 ∧
 safe T args vs ps h ∧
 (∀xs. driving T args vs ps (enc h) (enc xs) ⇒ ∃y. calls [F;T;F;T;T;F] [tag;enc xs] y) ⇒
 safe F (Cell tag args) vs ps h
[~nil:] safe T Nil vs ps h
[~cons:] safe F x vs ps h ∧ safe T args vs ps h ⇒ safe T (Cell x args) vs ps h
End
Theorem productive:
 ∀mode x vs ps h. safe mode x vs ps h ⇒
 ∃y. driving mode x vs ps (enc h) y ∧ (mode ⇒ ∃xs. y = enc xs)
Proof
 ho_match_mp_tac safe_ind >> simp [] >> rpt strip_tac
 >- metis_tac [driving_quote]
 >- metis_tac [drive_lookup]
 >- metis_tac [driving_lambda]
 >- metis_tac [driving_perform]
 >- metis_tac [driving_yes,driving_no,driving_open]
 >- (gvs [enc_def] >> metis_tac [dynamic_enter])
 >- (gvs [] >> res_tac >> drule_all selected_key >> metis_tac [driving_enter])
 >- (gvs [] >> metis_tac [driving_prim])
 >- (qexists_tac ‘Nil’ >> simp [driving_nil] >> metis_tac [enc_def]) >>
 gvs [] >> metis_tac [driving_cons,enc_def]
QED
Theorem drive_success:
 safe F x vs ps h ⇒ ∃y. calls [F;F;T;T;T;F] [x;vs;ps;enc h] y
Proof strip_tac >> drule productive >> simp [] >> strip_tac >> drule driving_run >> simp [] >> metis_tac []
QED

Inductive enabled:
[~found:] parametersD vs pats dyn ∧ safe F e vs pats h ∧
 (∀y. driving F e vs pats (enc h) y ⇒ scan F y ks) ⇒
 enabled (rowD name vs e::p) (enc [name;pats]) h dyn ks
[~later:] name ≠ other ∧ enabled p (enc [name;pats]) h dyn ks ⇒
 enabled (rowD other vs e::p) (enc [name;pats]) h dyn ks
End
Theorem enabled_row:
 ∀p k h dyn ks. enabled p k h dyn ks ⇒
 ∃y. selects p k (enc h) dyn y ∧ scan F y ks
Proof
 ho_match_mp_tac enabled_ind >> rpt strip_tac
 >- (drule productive >> simp [] >> metis_tac [selects_found]) >>
 metis_tac [selects_later]
QED
Theorem online_success:
 closed next a ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ∧
 (∀k h. (k,h) ∈ a ⇒ enabled p k (if LENGTH h < LENGTH p then k::h else []) (f k h) (next k h)) ⇒
 ∃g out. generated p s next f g out
Proof
 strip_tac >>
 ‘∀k h. ∃y. (k,h) ∈ a ⇒
   selects p k (if LENGTH h < LENGTH p then Cell k (enc h) else Nil) (f k h) y ∧
   scan F y (next k h)’ by
   (rpt gen_tac >> Cases_on ‘(k,h) ∈ a’ >> simp [] >>
    first_x_assum (qspecl_then [‘k’,‘h’] mp_tac) >> simp [] >>
    Cases_on ‘LENGTH h < LENGTH p’ >> simp [] >> strip_tac >>
    drule enabled_row >> simp [enc_def]) >>
 fs [SKOLEM_THM] >> metis_tac [driver]
QED
val _=export_theory();
