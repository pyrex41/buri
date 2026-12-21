open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory LinkTheory CoreReadTheory RawTheory KeysTheory SearchTheory
 EffectRowsTheory DynDriveTheory HeapTheory RetimingTheory FlexRowsTheory;
val _=new_theory "AutoEscape";

Definition erase_def:
 (erase (IfK g a b) = erase a) ∧
 (erase (Lam i v a) = Lam i v (erase a)) ∧
 (erase (Prim k a) = Prim k (erase a)) ∧
 (erase (More a b) = More (erase a) (erase b)) ∧
 (erase (Invoke f a) = Invoke f (erase a)) ∧
 (erase e = e)
End

(* A source-only judgment. No target program, graph or certificate input.
   The static main formal is true. The other formal is arbitrary. *)
Inductive fragment:
[~var:] MEM x vs ∧ x ≠ 113 ⇒ fragment vs (Var x)
[~perform:] fragment vs a ⇒ fragment vs (Prim PerformK (More a (Lit Nil)))
[~call:] MEM x vs ∧ x ≠ 113 ∧ fragment vs a ⇒
 fragment vs (Invoke (Var x) (More a (Lit Nil)))
[~branch:] fragment vs a ⇒ fragment vs (IfK (Var 113) a dead)
[~lam:] x ≠ 113 ∧ fragment (x::vs) a ∧
 ((used (Lam i (SOME x) a) = []) ⇔ (used (Lam i (SOME x) (erase a)) = [])) ⇒
 fragment vs (Lam i (SOME x) a)
End

Theorem live_subset:
 ∀vs a. fragment vs a ⇒ ∀v. MEM v (used (erase a)) ⇒ MEM v (used a)
Proof
 ho_match_mp_tac fragment_ind >> simp [used_def,erase_def,MEM_FILTER] >> metis_tac []
QED
Definition aligned_def:
 aligned l a r ⇔
 (MEM 113 (used a) ⇒ ALOOKUP l 113 = SOME (Sym 1)) ∧
 ∀x. MEM x (used (erase a)) ⇒ ∃v. ALOOKUP l x = SOME v ∧ ALOOKUP r x = SOME v
End
Theorem filtered_slot:
 MEM x (used a) ∧ SOME x ≠ arg ⇒
 ALOOKUP (captures arg a l) x = ALOOKUP l x
Proof
 simp [captures_def,used_def,MEM_FILTER] >>
 Induct_on ‘l’ >> simp [] >> Cases >> simp [ALOOKUP_def] >>
 rw [] >> gvs [ALOOKUP_def,MEM_FILTER]
QED

Theorem under_lambda:
 fragment (x::vs) a ∧ x ≠ 113 ∧ aligned l (Lam i (SOME x) a) r ⇒
 ∀v. aligned ((x,v)::captures (SOME x) a l) a
              ((x,v)::captures (SOME x) (erase a) r)
Proof
 simp [aligned_def,used_def,erase_def,MEM_FILTER,ALOOKUP_def] >>
 rpt strip_tac >> rw [] >> metis_tac [filtered_slot,live_subset,optionTheory.SOME_11]
QED
Theorem same_allocation:
 fragment (x::vs) a ∧ aligned l (Lam i (SOME x) a) r ∧
 ((used (Lam i (SOME x) a) = []) ⇔ (used (Lam i (SOME x) (erase a)) = [])) ⇒
 ((captures (SOME x) a l = []) ⇔ (captures (SOME x) (erase a) r = []))
Proof
 Cases_on ‘used (Lam i (SOME x) (erase a)) = []’
 >- (fs [captures_def,used_def] >> rw [] >> simp []) >>
 ‘∃z. MEM z (used (Lam i (SOME x) (erase a)))’ by (Cases_on ‘used (Lam i (SOME x) (erase a))’ >> gvs [] >> metis_tac [MEM]) >>
 fs [aligned_def,erase_def,used_def,MEM_FILTER] >> rpt strip_tac >>
 ‘∃v. ALOOKUP l z = SOME v ∧ ALOOKUP r z = SOME v’ by metis_tac [] >>
 ‘MEM z (used a)’ by metis_tac [live_subset] >>
 ‘ALOOKUP (captures (SOME x) a l) z = SOME v ∧
  ALOOKUP (captures (SOME x) (erase a) r) z = SOME v’ by
    metis_tac [filtered_slot,optionTheory.SOME_11] >>
 Cases_on ‘captures (SOME x) a l = []’ >> Cases_on ‘captures (SOME x) (erase a) r = []’ >> gvs [ALOOKUP_def]
QED

Theorem auto_flex:
 ∀vs a. fragment vs a ⇒ ∀l r. aligned l a r ⇒ flex p q N l a r (erase a)
Proof
 ho_match_mp_tac fragment_strongind >> rpt conj_tac >> rpt strip_tac
 >- (fs [aligned_def,used_def,erase_def] >> irule flex_value >> simp [leaf_def])
 >- (simp [erase_def] >> irule flex_prim >> irule flex_pair >>
     conj_tac >- (first_x_assum irule >> fs [aligned_def,used_def,erase_def]) >> irule flex_value >> simp [leaf_def])
 >- (simp [erase_def] >> irule flex_invoke >>
     conj_tac
     >- (irule flex_value >> fs [aligned_def,used_def,erase_def,leaf_def] >>
         first_x_assum (qspec_then ‘x’ mp_tac) >> simp [] >> strip_tac >> simp []) >>
     irule flex_pair >> conj_tac
     >- (first_x_assum irule >> fs [aligned_def,used_def,erase_def] >> metis_tac []) >>
     irule flex_value >> simp [leaf_def])
 >- (simp [erase_def] >> irule flex_yes >> conj_tac >> fs [aligned_def,used_def,erase_def,leaf_def])
 >> simp [erase_def] >> irule flex_lambda >> conj_tac >> metis_tac [under_lambda,same_allocation]
QED

Definition bound_def:
 bound vs ns ps ⇔
 binding (Sym 113) ns ps (enc [Sym 8;Sym 1]) ∧
 ∀x. MEM x vs ⇒ binding (Sym x) ns ps (Sym x)
End
Theorem extend_bound:
 bound vs ns ps ∧ x ≠ 113 ⇒
 bound (x::vs) (Cell (Sym x) ns) (Cell (Sym 9) ps)
Proof
 simp [bound_def] >> rpt strip_tac >> gvs [] >>
 TRY (irule binding_dynamic >> NO_TAC) >>
 TRY (irule binding_skip >> simp [] >> NO_TAC) >> Cases_on ‘x = x'’ >> gvs [binding_dynamic] >> irule binding_skip >> simp []
QED
Theorem auto_drive:
 ∀vs a. fragment vs a ⇒ ∀ns ps. bound vs ns ps ⇒
 driving F (pack a) ns ps h (pack (erase a))
Proof
 ho_match_mp_tac fragment_ind >>
 simp [pack_def,erase_def,opTag_def] >> rpt strip_tac
 >- metis_tac [drive_lookup,bound_def]
 >- (irule (REWRITE_RULE [enc_def] driving_perform) >> metis_tac [])
 >- (irule (REWRITE_RULE [enc_def] drive_invoke) >> metis_tac [drive_lookup,bound_def])
 >- (irule (REWRITE_RULE [enc_def] driving_yes) >> fs [bound_def,enc_def] >>
     metis_tac [drive_lookup])
 >> irule (REWRITE_RULE [enc_def] driving_lambda) >> metis_tac [extend_bound]
QED
val _=export_theory();


