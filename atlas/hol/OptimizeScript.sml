open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory DepthTheory
 CoreReadTheory UniversalTheory HeapTheory SharingTheory;
val _=new_theory "Optimize";
(* View records a source depth, with no effect or allocation. *)
Definition choose_def:
 choose g a b =
 if g = Quoted (Sym 1) then View a else
 if g = Quoted (Sym 0) then View b else IfK g a b
End
Theorem choose_ok:
 evalK p n env (choose g a b) w = evalK p n env (IfK g a b) w
Proof
 rw [choose_def] >> Cases_on ‘n’ >> PURE_ONCE_REWRITE_TAC [evalK_def] >> simp [] >>
 Cases_on ‘n'’ >> simp [evalK_def,nextK_def]
QED
Definition pureD_def:
 pureD a = case a of ([],OK v) => SOME v | _ => NONE
End
Theorem pure_lift:
 pureD a = SOME v ⇒ liftK a w = (OK v,w)
Proof
 PairCases_on ‘a’ >> Cases_on ‘a0’ >> Cases_on ‘a1’ >> simp [pureD_def,liftK_def]
QED
Definition reduce2_def:
 reduce2 op a b =
 if op=ConsK then SOME (Cell a b)
 else if op=EqK then SOME (truth (a=b))
 else if op=AddK then pureD (addD a b)
 else if op=SubK then pureD (subD a b)
 else if op=MulK then pureD (mulD a b)
 else if op=LtK then pureD (lessD a b)
 else NONE
End
Theorem reduce2_ok:
 reduce2 op a b = SOME v ⇒ stepK op [a;b] w = (OK v,w)
Proof
 rw [reduce2_def] >> gvs [stepK_def] >>
 TRY (irule pure_lift >> simp [equalD_def,ret_def,pureD_def])
QED
Definition foldK_def:
 (foldK op (More (Quoted a) (More (Quoted b) (Lit Nil))) =
   case reduce2 op a b of
     SOME v => View (View (View (Quoted v)))
   | NONE => Prim op (More (Quoted a) (More (Quoted b) (Lit Nil)))) ∧
 (foldK op args = Prim op args)
End
Theorem fold_ok:
 ∀op args n. evalK p n env (foldK op args) w = evalK p n env (Prim op args) w
Proof
 ho_match_mp_tac foldK_ind >> rw [foldK_def] >>
 CASE_TAC >> simp [] >> drule reduce2_ok >> strip_tac >>
 Cases_on ‘n’ >> simp [evalK_def] >> Cases_on ‘n'’ >> simp [evalK_def,nextK_def] >>
 Cases_on ‘n’ >> simp [evalK_def,nextK_def] >> Cases_on ‘n'’ >>
 simp [evalK_def,nextK_def,argsK_def]
QED
val _=export_theory();


