open HolKernel Parse boolLib bossLib listTheory arithmeticTheory SpecializeTheory MachineTheory
 GenerateTheory RawTheory KeysTheory SearchTheory;
val _=new_theory "KeySound";
Theorem enc_inj[simp]:
 ∀xs ys. enc xs = enc ys ⇔ xs = ys
Proof Induct >> Cases_on ‘ys’ >> simp [enc_def]
QED
Theorem unique_call:
 calls path xs u ∧ calls path xs v ⇒ u = v
Proof
 simp [calls_def,yields_def] >> strip_tac >>
 ‘b ≤ b+b' ∧ b' ≤ b+b'’ by decide_tac >>
 ‘ret u = ret v’ by metis_tac [] >> fs [ret_def]
QED
Theorem edge_inj:
 edgeD f rs xs i = edgeD f qs xs j ⇒ rs = qs
Proof simp [edgeD_def]
QED
Definition holesD_def:
 holesD (xs:datum list) = MAP (λ_. Sym 9) xs
End
Theorem holesD_ok:
 ∀xs. enc (holesD xs) = blanks (LENGTH xs) ∧ prune (holesD xs) xs = xs
Proof simp [holesD_def] >> Induct >> simp [holesD_def,enc_def,blanks_def,prune_def]
QED
Theorem holesD_covers:
 ∀xs ps ys. LENGTH ps = LENGTH xs ∧ LIST_REL holds ps ys ⇒
 LIST_REL retains ps (holesD xs) ∧ LIST_REL holds (holesD xs) ys
Proof simp [holesD_def] >> Induct >> Cases_on ‘ps’ >> simp [holesD_def,holds_any] >> metis_tac []
QED
Definition eligible_def:
 eligible f ps xs h ⇔ EVERY (ancestor f ps) h ∧
 LIST_REL (λx p. calls [T;T;F;F;T;T] [x] p) xs ps
End
Theorem enter_all:
 eligible f ps xs h ∧ LIST_REL holds ps ys ⇒
 ∃rs why. calls [F;T;T;T;F] [f;enc xs;enc h] (edgeD f rs xs why) ∧
 LIST_REL holds rs ys ∧ LIST_REL retains ps rs ∧ MEM why [Sym 32;Sym 72;Sym 82]
Proof
 Cases_on ‘h’ >> PURE_REWRITE_TAC [eligible_def] >> strip_tac
 >- (qexistsl_tac [‘holesD xs’,‘Sym 82’] >>
    ‘LENGTH ps = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
    ‘LIST_REL retains ps (holesD xs) ∧ LIST_REL holds (holesD xs) ys’ by metis_tac [holesD_covers] >> simp [edgeD_def,holesD_ok,enc_def] >>
    mp_tac frontier >>
    simp [canonical_def,enc_def]) >>
 metis_tac [enter_ok]
QED
Theorem selected_key:
 eligible f ps xs h ∧ LIST_REL holds ps seed ⇒
 ∃rs why. calls [F;T;T;T;F] [f;enc xs;enc h] (edgeD f rs xs why) ∧
 LIST_REL retains ps rs ∧ MEM why [Sym 32;Sym 72;Sym 82] ∧
 ∀ys. LIST_REL holds ps ys ⇒ LIST_REL holds rs ys
Proof
 strip_tac >> drule_all enter_all >> strip_tac >>
 qexistsl_tac [‘rs’,‘why’] >> simp [] >> rpt strip_tac >>
 ‘∃qs tag. calls [F;T;T;T;F] [f;enc xs;enc h] (edgeD f qs xs tag) ∧
 LIST_REL holds qs ys’ by metis_tac [enter_all] >>
 metis_tac [unique_call,edge_inj]
QED


(* Argument evaluation is left to right, threading the full machine world.
   Only a statically known, effect-free argument may disappear. *)
Definition arguments_def:
 (arguments ev [] (k:datum list -> world -> status # world) w = k [] w) ∧
 (arguments ev (x::xs) k w =
    nextK (ev x w) (λv h. arguments ev xs (λvs. k (v::vs)) h))
End
Definition predicts_def:
 predicts ev p x ⇔
 (∀v w. p = quoteD v ⇒ ev x w = (OK v,w)) ∧
 (∀w v h. ev x w = (OK v,h) ⇒ holds p v)
End
Theorem strict_arguments:
 ∀ps rs xs k l w.
 LIST_REL (predicts ev) ps xs ∧ LIST_REL retains ps rs ∧
 (∀vs h. LIST_REL holds ps vs ⇒ k vs h = l (prune rs vs) h) ⇒
 arguments ev xs k w = arguments ev (prune rs xs) l w
Proof
 Induct >> Cases_on ‘rs’ >> Cases_on ‘xs’ >> simp [arguments_def] >>
 rpt strip_tac >> gvs [] >>
 Cases_on ‘staticD h’ >> simp [prune_def,arguments_def]
 >- (‘h = h''’ by metis_tac [retains_def] >>
     ‘∃v. h = quoteD v’ by metis_tac [staticD_def] >>
     ‘ev h' w = (OK v,w)’ by metis_tac [predicts_def] >>
     simp [nextK_def] >> first_x_assum irule >> simp [] >> rpt strip_tac >>
     qpat_x_assum ‘∀vs h. _’ (qspecl_then [‘v::vs’,‘h'''’] mp_tac) >>
     simp [prune_def] >> metis_tac [predicts_def]) >>
 Cases_on ‘ev h' w’ >> Cases_on ‘q’ >> simp [nextK_def] >>
 first_x_assum irule >> simp [] >> rpt strip_tac >>
 qpat_x_assum ‘∀vs h. _’ (qspecl_then [‘d::vs’,‘h'''’] mp_tac) >>
 simp [prune_def] >> metis_tac [predicts_def]
QED
Theorem enter_preservation:
 eligible f ps xs h ∧ LIST_REL holds ps seed ∧ LIST_REL (predicts ev) ps xs ⇒
 ∃rs why. calls [F;T;T;T;F] [f;enc xs;enc h] (edgeD f rs xs why) ∧
 MEM why [Sym 32;Sym 72;Sym 82] ∧
 (∀ys. LIST_REL holds ps ys ⇒ LIST_REL holds rs ys) ∧
 ∀k l w. (∀vs state. LIST_REL holds rs vs ⇒ k vs state = l (prune rs vs) state) ⇒
 arguments ev xs k w = arguments ev (prune rs xs) l w
Proof
 strip_tac >> drule_all selected_key >> strip_tac >>
 qexistsl_tac [‘rs’,‘why’] >> simp [] >> rpt strip_tac >>
 irule strict_arguments >> qexists_tac ‘ps’ >> simp [] >> metis_tac []
QED
val _=export_theory();
