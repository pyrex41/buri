open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory DepthTheory
 CoreReadTheory UniversalTheory HeapTheory SharingTheory OptimizeTheory;
val _=new_theory "Drive";
(* A key fixes a variable at this entry. Unknown calls fold to their
   original row. Never specialize under a binder or renumber a site. *)
Definition drive_def:
 (drive u s (Var x) = if SOME x=u then Quoted s else Var x) ∧
 (drive u s (IfK g a b) = choose (drive u s g) (drive u s a) (drive u s b)) ∧
 (drive u s (More a b) = More (drive u s a) (drive u s b)) ∧
 (drive u s (Prim op a) = foldK op (drive u s a)) ∧
 (drive u s (Named f a) = Named f (drive u s a)) ∧
 (drive u s (Invoke a b) = Invoke (drive u s a) (drive u s b)) ∧
 (drive u s (SeqK a b) = SeqK (drive u s a) (drive u s b)) ∧
 (drive u s (Trap a b) = Trap (drive u s a) (drive u s b)) ∧
 (drive u s (Local v a b) = Local v (drive u s a) b) ∧
 (drive u s (View a) = View (drive u s a)) ∧
 (drive u s e = e)
End
Theorem drive_sound:
 ∀e n w. (∀v. u = SOME v ⇒ ALOOKUP env v = SOME s) ⇒
 evalK p n env (drive u s e) w = evalK p n env e w
Proof
 Induct >> simp [drive_def,fold_ok,choose_ok] >> rpt gen_tac >>
 strip_tac >> rename1 ‘evalK p fuel env _ w = _’ >> Cases_on ‘fuel’ >> simp [drive_def] >>
 TRY IF_CASES_TAC >> gvs [] >>
 PURE_ONCE_REWRITE_TAC [evalK_def] >> simp [] >> AP_TERM_TAC >> simp [FUN_EQ_THM]
QED


open FrontTheory;
Definition optimize_def:
 optimize p = rows (λps b. drive NONE Nil b) p
End
Theorem optimize_all:
 ∀n env e w. evalK (optimize p) n env e w = evalK p n env e w
Proof
 Induct >- simp [evalK_def] >>
 rpt gen_tac >> Cases_on ‘e’ >> PURE_ONCE_REWRITE_TAC [evalK_def] >>
 simp [] >>
 ‘evalK (optimize p) n = evalK p n’ by simp [FUN_EQ_THM] >>
 simp [optimize_def,lookup_rows] >>
 Cases_on ‘ALOOKUP p n'’ >> simp [] >> PairCases_on ‘x’ >> simp [drive_sound]
QED
val _=export_theory();

