(* Compare two factored trees modulo let binders. Both projections of
   the scope must agree, so a target name cannot capture a free atom. *)
Definition alphaS_def:
 (alphaS 0 rho a b=F) ∧
 (alphaS (SUC n) rho (A x) (A y)=
  case (lookupS rho x,lookupS (MAP (λ(u,v). (v,u)) rho) y) of
    (NONE,NONE)=>x=y | (SOME v,SOME u)=>v=y ∧ u=x | _=>F) ∧
 (alphaS (SUC n) rho (L d xs) (L e ys)=
  (d=e ∧
   case (xs,ys) of
    ([A "let";A x;a;b],[A "let";A y;c;f])=>
      varS x ∧ varS y ∧ alphaS n rho a c ∧ alphaS n ((x,y)::rho) b f
   | _=> LENGTH xs=LENGTH ys ∧ EVERY (λ(a,b). alphaS n rho a b) (ZIP(xs,ys)))) ∧
 (alphaS (SUC n) rho _ _=F)
End
Definition compareS_def:
 compareS xs ys = case (readS xs,readS ys) of
 (SOME [L F a],SOME [L F b]) =>
 LENGTH a=10 ∧ LENGTH b=10 ∧ EL 9 a=EL 9 b ∧
 alphaS (SUC (LENGTH xs)) [] (L F a) (L F b)
 | _=>F
End
Theorem installed_capture:
 compareS actualFile lowerFile
Proof
 EVAL_TAC
QED
Theorem entry_unchanged:
 ∃xs ys. readS psFile=SOME [L F xs] ∧ readS actualFile=SOME [L F ys] ∧
 LENGTH xs=10 ∧ LENGTH ys=10 ∧ EL 9 xs=EL 9 ys ∧ xs≠ys
Proof
 simp [EVAL “readS psFile”,EVAL “readS actualFile”] >> EVAL_TAC
QED
val _=export_theory();
