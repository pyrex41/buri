open ActiveKeysTheory ReadyTheory FrontierTheory DerivationsTheory ProjectionTheory;
Definition allowed_def:
 allowed (opn:num) (n:num) ⇔
 (n=1 ∧ MEM opn [19;20;23;37;58]) ∨
 (n=2 ∧ MEM opn [7;16;17;29;62;63;126;134])
End
Inductive syntax:
[~var:] MEM i vs ⇒ syntax sigs vs F 0 (Sym i)
[~quote:] syntax sigs vs F 0 (enc [Sym 8;z])
[~lam:] syntax sigs (v::vs) F 0 e ⇒ syntax sigs vs F 0 (enc [Sym 42;Sym v;e])
[~perform:] syntax sigs vs F 0 e ⇒ syntax sigs vs F 0 (enc [Sym 43;e])
[~branch:] syntax sigs vs F 0 g ∧ syntax sigs vs F 0 a ∧ syntax sigs vs F 0 c ⇒
 syntax sigs vs F 0 (enc [Sym 15;g;a;c])
[~call:] MEM (Sym f,n) sigs ∧ syntax sigs vs T n args ⇒
 syntax sigs vs F 0 (Cell (Sym 5) (Cell (Sym f) args))
[~op:] allowed opn n ∧ syntax sigs vs T n args ⇒
 syntax sigs vs F 0 (Cell (Sym opn) args)
[~nil:] syntax sigs vs T 0 Nil
[~cons:] syntax sigs vs F 0 x ∧ syntax sigs vs T n xs ⇒
 syntax sigs vs T (SUC n) (Cell x xs)
End
Definition formals_def:
 formals vs = enc (MAP Sym vs)
End
Theorem here:
 holds pat z ⇒ ∃v. binding (Sym i) (Cell (Sym i) ns) (Cell pat ps) v ∧ tidy okey v
Proof
 PURE_ONCE_REWRITE_TAC [holds_cases] >> strip_tac >> gvs []
 >- metis_tac [binding_dynamic,tidy_sym]
 >- (qexists_tac ‘quoteD z’ >> conj_tac >- simp [quoteD_def,REWRITE_RULE [enc_def] binding_static] >> simp [tidy_quote])
 >> qexists_tac ‘vw p q (Sym i)’ >> conj_tac
 >- simp [vw_def,shapeD_def,binding_shape]
 >> metis_tac [tidy_view,tidy_parts,tidy_sym]
QED
Theorem slot:
 ∀vs ps seed i. MEM i vs ∧ LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ⇒
 ∃v. binding (Sym i) (formals vs) (enc ps) v ∧ tidy okey v
Proof
 Induct >> Cases_on ‘ps’ >> simp [] >> rpt gen_tac >>
 Cases_on ‘i=h'’ >> simp [] >> strip_tac >>
 PURE_ONCE_REWRITE_TAC [formals_def] >> simp [enc_def]
 >- metis_tac [here] >>
 fs [formals_def] >> metis_tac [binding_skip,datum_11]
QED
Theorem params_total:
 ∀vs ps seed. LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ⇒
 ∃dyn. parametersD (formals vs) (enc ps) dyn
Proof
 Induct >> Cases_on ‘ps’ >> simp [formals_def,enc_def]
 >- metis_tac [parametersD_empty] >>
 rpt strip_tac >> res_tac >>
 qpat_x_assum ‘holds _ _’ (strip_assume_tac o PURE_ONCE_REWRITE_RULE [holds_cases]) >>
 gvs [quoteD_def,shapeD_def,formals_def] >>
 metis_tac [parametersD_dynamic,parametersD_shaped,REWRITE_RULE [enc_def] parametersD_static]
QED

