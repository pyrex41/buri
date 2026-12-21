val prm=path "params";
val ab=path "abstraction";
Theorem params_cons:
 acalls ^kn [p] (truth (staticD p)) ∧ acalls ^prm [enc xs;enc ps] (enc (prune ps xs)) ⇒
 acalls ^prm [enc (x::xs);enc (p::ps)] (enc (prune (p::ps) (x::xs)))
Proof
 Cases_on ‘staticD p’ >> simp [truth_def,enc_def,prune_def] >> step "params" 2
QED
Theorem params_ok:
 ∀ps vs xs. LIST_REL holds ps vs ∧ LENGTH ps = LENGTH xs ⇒
 acalls ^prm [enc xs;enc ps] (enc (prune ps xs))
Proof
 Induct >> Cases_on ‘xs’ >> simp [] >> rpt strip_tac >> gvs []
 >- (simp [prune_def,enc_def] >> direct "params") >>
 irule params_cons >> metis_tac [known_ok]
QED
Theorem emit_origin:
 acalls ^ab [pol;v;originPath;Cell body evdata]
   (Cell (enc [Sym 167;quoteD (enc [pol;originPath]);v;body])
         (enc [Sym 175;originPath;pol;evdata]))
Proof simp [quoteD_def,enc_def] >> direct "abstraction"
QED
