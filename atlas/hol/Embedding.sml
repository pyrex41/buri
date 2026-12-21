open KeysTheory KeySoundTheory;
(* A size-free specification, including the language's signed rising rule. *)
Inductive home:
[~equal:] home a a
[~number:] (if m < 0 then n < 0 ∧ n < m else m < n) ⇒ home (Num m) (Num n)
[~left:] home a x ⇒ home a (Cell x y)
[~right:] home a y ⇒ home a (Cell x y)
[~pair:] home l x ∧ home r y ⇒ home (Cell l r) (Cell x y)
End
Theorem home_size:
 ∀a z. home a z ⇒ cost a ≤ cost z
Proof
 ho_match_mp_tac home_ind >> simp [cost_def] >> rpt strip_tac >>
 TRY (mp_tac (SPEC “x:datum” cost_pos)) >>
 TRY (mp_tac (SPEC “y:datum” cost_pos)) >> intLib.ARITH_TAC
QED
Theorem filter_exact:
 ∀a z. (¬(cap (cost z) < cap (cost a)) ∧ home a z) ⇔ home a z
Proof
 rpt gen_tac >> Cases_on ‘home a z’ >> simp [] >>
 drule home_size >> strip_tac >> drule cap_mono >> intLib.ARITH_TAC
QED
Theorem home_pair_iff:
 Cell l r ≠ Cell x y ⇒
 (home (Cell l r) (Cell x y) ⇔
  home l x ∧ home r y ∨ home (Cell l r) x ∨ home (Cell l r) y)
Proof strip_tac >> CONV_TAC (LAND_CONV (REWR_CONV home_cases)) >> simp [] >> metis_tac []
QED
Theorem home_leaf_iff:
 (∀l r. a ≠ Cell l r) ⇒
 (home a (Cell x y) ⇔ home a x ∨ home a y)
Proof strip_tac >> CONV_TAC (LAND_CONV (REWR_CONV home_cases)) >> simp [] >> metis_tac []
QED
Theorem atom_exact:
 (∀l r. z ≠ Cell l r) ⇒ calls ^em [a;z] (truth (home a z))
Proof
 strip_tac >> Cases_on ‘a=z’ >- (simp [home_equal,truth_def] >> direct "embed") >>
 Cases_on ‘z’ >> Cases_on ‘a’ >> fs [] >>
 TRY (simp [Once home_cases,truth_def] >> direct "embed" >> NO_TAC) >>
 rename1 ‘home (Num m) (Num n)’ >>
 ‘calls ^(path "rising") [Num m;Num n] (truth (if m < 0 then n < 0 ∧ n < m else m < n))’ by
   (simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >>
    simp (lessD_def::eqn "rising"::sim) >> Cases_on ‘m < 0’ >> Cases_on ‘n < 0’ >> simp []) >>
 drule embed_num >> simp [Once home_cases]
QED
Theorem embed_exact:
 ∀z a. calls ^em [a;z] (truth (home a z))
Proof
 Induct >> rpt gen_tac >> TRY (irule atom_exact >> simp [] >> NO_TAC) >>
 Cases_on ‘a = Cell z z'’ >- (simp [home_equal,truth_def] >> direct "embed") >>
 Cases_on ‘∃l r. a = Cell l r’
 >- (pop_assum strip_assume_tac >> gvs [] >>
    ‘Cell l r ≠ Cell z z'’ by simp [] >>
    drule home_pair_iff >> strip_tac >>
    PURE_ONCE_REWRITE_TAC [GSYM filter_exact] >> simp [] >>
    irule embed_pair >> simp [weight_ok]) >>
 ‘∀l r. a ≠ Cell l r’ by metis_tac [] >>
 drule home_leaf_iff >> strip_tac >>
 PURE_ONCE_REWRITE_TAC [GSYM filter_exact] >> simp [] >>
 irule embed_atom >> simp [weight_ok]
QED

(* The old overflow counterexample was this very call shape with
   cost x = 2^61 - 1. Here x and even the prior literal are arbitrary. *)
val shapePath=path "shapeof";
val drivePath=path "drive";
Theorem literal_shape:
 calls ^shapePath [quoteD v] (quoteD v)
Proof simp [quoteD_def] >> direct "shapeof"
QED
Theorem overflow_regression:
 ∀f x prior vs ps.
 ∃y. calls ^drivePath [enc [Sym 5;f;quoteD (Cell Nil x)];vs;ps;
                        enc [enc [f;enc [quoteD prior]]]] y
Proof
 rpt gen_tac >>
 qabbrev_tac ‘hist = [enc [f;enc [quoteD prior]]]’ >>
 qabbrev_tac ‘lit = quoteD (Cell Nil x)’ >>
 ‘eligible f [lit] [lit] hist’ by
   (simp [eligible_def,Abbr‘hist’,Abbr‘lit’,literal_shape,ancestor_def] >>
    metis_tac [holds_literal]) >>
 ‘LIST_REL holds [lit] [Cell Nil x]’ by simp [Abbr‘lit’,holds_literal] >>
 drule_all enter_all >> strip_tac >>
 ‘driving T (enc [lit]) vs ps (enc hist) (enc [lit])’ by
   (simp [enc_def,Abbr‘lit’,quoteD_def] >> irule driving_cons >>
    simp [driving_nil,REWRITE_RULE [enc_def] driving_quote]) >>
 drule_all driving_enter >> strip_tac >> drule driving_run >>
 simp [enc_def] >> metis_tac []
QED
val _=export_theory();
