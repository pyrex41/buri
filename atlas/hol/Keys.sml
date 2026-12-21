Definition quoteD_def:
 quoteD x = Cell (Sym 8) (Cell x Nil)
End
Definition shapeD_def:
 shapeD a b = Cell (Sym 86) (Cell a (Cell b Nil))
End
Inductive holds:
[~any:] holds (Sym 9) v
[~literal:] holds (quoteD v) v
[~pair:] holds p a ∧ holds q c ⇒ holds (shapeD p q) (Cell a c)
End
Definition peel_def:
 peel v p ⇔ p = Sym 9 ∨
   ∃a c l r. p = shapeD l r ∧ v = Cell a c ∧ holds l a ∧ holds r c
End
Theorem split_ok:
 ∀p v. holds p v ⇒ ∃q. calls ^sp [p] q ∧ peel v q
Proof
 ho_match_mp_tac holds_strongind >> rpt strip_tac
 >- (qexists_tac ‘Sym 9’ >> simp [peel_def] >> direct "split")
 >- (Cases_on ‘v’ >>
    TRY (qexists_tac ‘Sym 9’ >> simp [peel_def,quoteD_def] >> direct "split" >> NO_TAC) >>
    qexists_tac ‘shapeD (quoteD d) (quoteD d0)’ >> conj_tac
    >- (simp [shapeD_def,quoteD_def] >> direct "split") >>
    simp [peel_def,holds_literal] >> metis_tac [holds_literal]) >>
 qexists_tac ‘shapeD p p'’ >> conj_tac >- (simp [shapeD_def] >> direct "split") >>
 simp [peel_def] >> metis_tac []
QED
Theorem join_pair:
 calls ^mg [a;c] x ∧ calls ^mg [d;e] y ⇒
 calls ^cp [shapeD a d;shapeD c e] (shapeD x y)
Proof simp [shapeD_def] >> step "couple" 2
QED
Definition staticD_def:
 staticD p ⇔ ∃v. p = quoteD v
End

Theorem dynamic_keys[simp]:
 ¬staticD (Sym 9) ∧ ¬staticD (shapeD p q)
Proof simp [staticD_def,shapeD_def,quoteD_def]
QED
Definition retains_def:
 retains p r ⇔ staticD r ⇒ r = p
End
Theorem same_key[simp]:
 retains p p ∧ retains p (Sym 9) ∧ retains p (shapeD a c)
Proof simp [retains_def]
QED
Theorem join_ok:
 ∀m u v p q. mass u = m ∧ holds p u ∧ holds q v ⇒
 ∃r. calls ^mg [p;q] r ∧ holds r u ∧ holds r v ∧ retains q r
Proof
 ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> strip_tac >>
 rpt gen_tac >> strip_tac >>
 Cases_on ‘p=q’ >- (qexists_tac ‘p’ >> gvs [] >> direct "msg") >>
 ‘∃l. calls ^sp [p] l ∧ peel u l’ by metis_tac [split_ok] >>
 ‘∃r. calls ^sp [q] r ∧ peel v r’ by metis_tac [split_ok] >>
 ‘∃z. calls ^cp [l;r] z ∧ holds z u ∧ holds z v ∧ retains q z’ suffices_by
 (strip_tac >> qexists_tac ‘z’ >> simp [] >>
  qpat_x_assum ‘calls _ [p] l’ (fn a=>qpat_x_assum ‘calls _ [q] r’ (fn c=>
  qpat_x_assum ‘calls _ [l;r] z’ (fn d=>mp_tac(LIST_CONJ [a,c,d])))) >> step "msg" 3) >>
 Cases_on ‘l = Sym 9’ >- (qexists_tac ‘Sym 9’ >> simp [holds_any] >> direct "couple") >>
 Cases_on ‘r = Sym 9’ >- (qexists_tac ‘Sym 9’ >> simp [holds_any] >> direct "couple") >>
 gvs [peel_def,mass_def] >>
‘mass a < SUC (mass a + mass c) ∧ mass c < SUC (mass a + mass c)’ by decide_tac >>
 ‘∃z. calls ^mg [l';l''] z ∧ holds z a ∧ holds z a'’ by metis_tac [] >>
 ‘∃w. calls ^mg [r';r''] w ∧ holds w c ∧ holds w c'’ by metis_tac [] >>
 qexists_tac ‘shapeD z w’ >> simp [join_pair,holds_pair]
QED
Theorem generalize_cons:
 calls ^mg [p;q] r ∧ calls ^ge [enc ps;enc qs] (enc rs) ⇒
 calls ^ge [enc (p::ps);enc (q::qs)] (enc (r::rs))
Proof simp [enc_def] >> step "generalize" 2
QED
Theorem generalization:
 ∀ps qs xs ys. LIST_REL holds ps xs ∧ LIST_REL holds qs ys ∧ LENGTH ps = LENGTH qs ⇒
 ∃rs. calls ^ge [enc ps;enc qs] (enc rs) ∧ LIST_REL holds rs xs ∧ LIST_REL holds rs ys ∧ LIST_REL retains qs rs
Proof
 Induct >> Cases_on ‘qs’ >> simp [] >> rpt strip_tac >> gvs []
 >- (simp [enc_def] >> direct "generalize") >>
 first_x_assum (qspecl_then [‘t’,‘ys'’,‘ys''’] mp_tac) >> simp [] >> strip_tac >>
 ‘∃r. calls ^mg [h';h] r ∧ holds r y ∧ holds r y' ∧ retains h r’ by metis_tac [join_ok] >>
 qexists_tac ‘r::rs’ >> simp [generalize_cons]
QED
Theorem agree_pair:
 calls ^ac [a;x] (truth left) ∧ calls ^ac [c;y] (truth right) ⇒
 calls ^ag [shapeD a c;shapeD x y] (truth (left ∧ right))
Proof
 Cases_on ‘left’ >> Cases_on ‘right’ >> simp [shapeD_def,truth_def] >> step "agree" 2
QED
Theorem accept_shape:
 shapeD a c ≠ q ∧ calls ^sp [q] r ∧ calls ^ag [shapeD a c;r] z ⇒
 calls ^ac [shapeD a c;q] z
Proof simp [shapeD_def] >> step "accept" 2
QED
Theorem accepts_value:
 ∀p u. holds p u ⇒ ∀q v. holds q v ⇒
 ∃ok. calls ^ac [p;q] (truth ok) ∧ (ok ⇒ holds p v ∧ retains q p)
Proof
 ho_match_mp_tac holds_strongind >> rpt strip_tac
 >- (qexists_tac ‘T’ >> simp [holds_any,truth_def] >> Cases_on ‘Sym 9=q’ >> direct "accept")
 >- (Cases_on ‘quoteD u=q’
     >- (qexists_tac ‘T’ >> gvs [truth_def] >> direct "accept") >>
     qexists_tac ‘F’ >> fs [truth_def,quoteD_def] >> direct "accept") >>
 Cases_on ‘shapeD p p'=q’
 >- (qexists_tac ‘T’ >> gvs [truth_def] >> direct "accept") >>
 ‘∃r. calls ^sp [q] r ∧ peel v r’ by metis_tac [split_ok] >>
 fs [peel_def]
 >- (gvs [] >> qexists_tac ‘F’ >> simp [truth_def] >>
     irule accept_shape >> simp [] >> qexists_tac ‘Sym 9’ >> simp [] >> direct "agree") >>
 gvs [] >>
 ‘∃i. calls ^ac [p;l] (truth i) ∧ (i ⇒ holds p a)’ by metis_tac [] >>
 ‘∃j. calls ^ac [p';r'] (truth j) ∧ (j ⇒ holds p' c)’ by metis_tac [] >>
 qexists_tac ‘i ∧ j’ >> simp [] >> metis_tac [agree_pair,accept_shape,holds_pair]
QED


Theorem instance_cons:
 calls ^ac [p;q] (truth i) ∧ calls ^ins [enc ps;enc qs] (truth j) ⇒
 calls ^ins [enc (p::ps);enc (q::qs)] (truth (i ∧ j))
Proof Cases_on ‘i’ >> Cases_on ‘j’ >> simp [truth_def,enc_def] >> step "instance" 2
QED
Theorem instance_ok:
 ∀ps qs xs ys. LIST_REL holds ps xs ∧ LIST_REL holds qs ys ∧ LENGTH ps = LENGTH qs ⇒
 ∃ok. calls ^ins [enc ps;enc qs] (truth ok) ∧ (ok ⇒ LIST_REL holds ps ys ∧ LIST_REL retains qs ps)
Proof
 Induct >> Cases_on ‘qs’ >> simp [] >> rpt strip_tac >> gvs []
 >- (qexists_tac ‘T’ >> simp [enc_def,truth_def] >> direct "instance") >>
 first_x_assum (qspecl_then [‘t’,‘ys'’,‘ys''’] mp_tac) >> simp [] >> strip_tac >>
 ‘∃i. calls ^ac [h';h] (truth i) ∧ (i ⇒ holds h' y' ∧ retains h h')’ by metis_tac [accepts_value] >>
 qexists_tac ‘i ∧ ok’ >> simp [instance_cons] >> metis_tac []
QED
Definition cost_def:
 (cost (Cell l r) = 1 + (cost l + cost r):int) ∧ (cost x = 1)
End
Theorem cost_pos:
 ∀x. 0 < cost x
Proof Induct >> simp [cost_def] >> intLib.ARITH_TAC
QED
(* The parent adds two truncated child costs before truncating its own.
   The largest intermediate is exactly INT_MAX(:62). *)
Definition cap_def:
 cap (n:int) = if n < 1152921504606846975 then n else 1152921504606846975
End
Theorem cap_mono:
 ∀a b. a ≤ b ⇒ cap a ≤ cap b
Proof rw [cap_def] >> intLib.ARITH_TAC
QED
Theorem capped_children:
 ∀x y. fits (cap (cost x) + cap (cost y)) ∧
 fits (1 + (cap (cost x) + cap (cost y))) ∧
 cap (1 + (cap (cost x) + cap (cost y))) = cap (cost (Cell x y))
Proof
 rpt gen_tac >> mp_tac (SPEC “x:datum” cost_pos) >> mp_tac (SPEC “y:datum” cost_pos) >>
 simp [cost_def,fits_def] >> rpt strip_tac >> rw [cap_def] >> intLib.ARITH_TAC
QED
val clamp=path "clamp-weight";
Theorem clamp_ok:
 calls ^clamp [Num n] (Num (cap n))
Proof
 simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >>
 simp (eqn "clamp-weight"::lessD_def::cap_def::sim) >>
 Cases_on ‘n < 1152921504606846975’ >> simp []
QED
Theorem weight_step:
 calls ^wt [x] (Num u) ∧ calls ^wt [y] (Num v) ∧
 calls ^clamp [Num (1+(u+v))] (Num z) ∧ fits (u+v) ∧ fits (1+(u+v)) ⇒
 calls ^wt [Cell x y] (Num z)
Proof
 step "weight" 3 >> fs [addD_def,checked_def,bind_ret]
QED
Theorem weight_ok:
 ∀x. calls ^wt [x] (Num (cap (cost x)))
Proof
 Induct >> rpt gen_tac >> TRY (simp [cost_def,cap_def] >> direct "weight" >> NO_TAC) >>
 irule weight_step >> qexistsl_tac [‘cap (cost x)’,‘cap (cost x')’] >>
 simp [capped_children] >> mp_tac (SPEC “1 + (cap (cost x) + cap (cost x'))” (GEN_ALL clamp_ok)) >> simp [capped_children]
QED
val rising=path "rising";
Theorem rising_ok:
 ∃u. calls ^rising [Num a;Num c] (truth u)
Proof
 qexists_tac ‘if a < 0 then c < 0 ∧ c < a else a < c’ >>
 simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >>
 simp (lessD_def::eqn "rising"::sim) >> Cases_on ‘a < 0’ >> Cases_on ‘c < 0’ >> simp []
QED
Theorem embed_num:
 calls ^rising [Num a;Num c] (truth i) ⇒
 calls ^em [Num a;Num c] (truth (a=c ∨ i))
Proof
 Cases_on ‘a=c’ >- (simp [truth_def] >> strip_tac >> direct "embed") >>
 simp [] >> step "embed" 1
QED
Theorem embed_atom:
 (∀l r. a ≠ Cell l r) ∧
 calls ^wt [a] (Num u) ∧ calls ^wt [Cell x y] (Num v) ∧
 calls ^em [a;x] (truth i) ∧ calls ^em [a;y] (truth j) ⇒
 calls ^em [a;Cell x y] (truth (¬(v < u) ∧ (i ∨ j)))
Proof
 Cases_on ‘a’ >> simp [] >> Cases_on ‘i’ >> Cases_on ‘j’ >> Cases_on ‘v<u’ >>
 simp [truth_def] >> step "embed" 4 >> simp (lessD_def::sim)
QED
Theorem embed_pair:
 Cell l r ≠ Cell x y ∧
 calls ^wt [Cell l r] (Num u) ∧ calls ^wt [Cell x y] (Num v) ∧
 calls ^em [l;x] (truth i) ∧ calls ^em [r;y] (truth j) ∧
 calls ^em [Cell l r;x] (truth k) ∧ calls ^em [Cell l r;y] (truth t) ⇒
 calls ^em [Cell l r;Cell x y] (truth (¬(v < u) ∧ (i ∧ j ∨ k ∨ t)))
Proof
 simp [truth_def] >> step "embed" 6 >> simp (lessD_def::sim) >>
 Cases_on ‘i’ >> Cases_on ‘j’ >> Cases_on ‘k’ >> Cases_on ‘t’ >> Cases_on ‘v<u’ >> fs sim >> Cases_on ‘l=x’ >> gvs sim
QED


Theorem atom_embed:
 (∀l r. z ≠ Cell l r) ⇒ ∃i. calls ^em [a;z] (truth i)
Proof
 strip_tac >> Cases_on ‘a=z’ >- (qexists_tac ‘T’ >> simp [truth_def] >> direct "embed") >>
 Cases_on ‘z’ >> Cases_on ‘a’ >> fs [] >>
 TRY (qexists_tac ‘F’ >> simp [truth_def] >> direct "embed" >> NO_TAC) >>
 metis_tac [rising_ok,embed_num]
QED
Theorem embed_ok:
 ∀z a. ∃i. calls ^em [a;z] (truth i)
Proof
 Induct >> rpt strip_tac >> TRY (irule atom_embed >> simp [] >> NO_TAC) >>
 Cases_on ‘a = Cell z z'’ >- (qexists_tac ‘T’ >> simp [truth_def] >> direct "embed") >>

 ‘∃i. calls ^em [a;z] (truth i)’ by metis_tac [] >>
 ‘∃j. calls ^em [a;z'] (truth j)’ by metis_tac [] >>
 Cases_on ‘∃l r. a = Cell l r’
 >- (pop_assum strip_assume_tac >> gvs [] >>
     ‘Cell l r ≠ Cell z z'’ by simp [] >>
     metis_tac [weight_ok,embed_pair]) >>
 metis_tac [weight_ok,embed_atom]
QED


Theorem alternatives:
 holds p u ⇒ p = Sym 9 ∨ p = quoteD u ∨ ∃l r. p = shapeD l r
Proof rw [Once holds_cases] >> metis_tac []
QED
Theorem growing_ok:
 holds p u ∧ holds q v ⇒ ∃i. calls ^gr [p;q] (truth i)
Proof
 strip_tac >> Cases_on ‘p=q’ >- (qexists_tac ‘T’ >> simp [truth_def] >> direct "growing") >>
 ‘p = Sym 9 ∨ p = quoteD u ∨ ∃l r. p = shapeD l r’ by metis_tac [alternatives] >>
 ‘q = Sym 9 ∨ q = quoteD v ∨ ∃l r. q = shapeD l r’ by metis_tac [alternatives] >>
 gvs [shapeD_def,quoteD_def] >>
 TRY (qexists_tac ‘T’ >> simp [truth_def] >> direct "growing" >> NO_TAC) >>
 TRY (qexists_tac ‘F’ >> simp [truth_def] >> direct "growing" >> NO_TAC) >>
 TRY (qexists_tac ‘T’ >> simp [truth_def] >> direct "growing" >> Cases_on ‘l=l'’ >> gvs [] >> NO_TAC) >>
 ‘∃i. calls ^em [u;v] (truth i)’ by metis_tac [embed_ok] >>
 qexists_tac ‘i’ >> pop_assum mp_tac >> step "growing" 1
QED
Theorem embeds_cons:
 calls ^gr [p;q] (truth i) ∧ calls ^ga [enc ps;enc qs] (truth j) ⇒
 calls ^ga [enc (p::ps);enc (q::qs)] (truth (i ∧ j))
Proof Cases_on ‘i’ >> Cases_on ‘j’ >> simp [truth_def,enc_def] >> step "embeds" 2
QED
Theorem embeds_ok:
 ∀ps qs xs ys. LIST_REL holds ps xs ∧ LIST_REL holds qs ys ∧ LENGTH ps = LENGTH qs ⇒ ∃ok. calls ^ga [enc ps;enc qs] (truth ok)
Proof
 Induct >> Cases_on ‘qs’ >> simp [] >> rpt strip_tac >> gvs []
 >- (qexists_tac ‘T’ >> simp [enc_def,truth_def] >> direct "embeds") >>
 metis_tac [growing_ok,embeds_cons]
QED
Definition ancestor_def:
 ancestor f ps k ⇔
 ∃name qs. k = enc [name;enc qs] ∧
 (name = f ⇒ LENGTH ps = LENGTH qs ∧ ∃xs. LIST_REL holds qs xs)
End
Theorem whistle_same:
 calls ^ga [enc qs;enc ps] (truth i) ∧ calls ^wh [f;enc ps;enc h] z ⇒
 calls ^wh [f;enc ps;enc (enc [f;enc qs]::h)] (if i then enc qs else z)
Proof Cases_on ‘i’ >> simp [enc_def,truth_def] >> step "whistle" 2
QED

val _=export_theory();
