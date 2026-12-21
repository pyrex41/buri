open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open RelabelFactsTheory;
val _=new_theory "RelabelOps";
Theorem sym_re[simp]:
 rd f x = Sym i ⇔ x = Sym i
Proof Cases_on ‘x’ >> simp [rd_def]
QED
Theorem nil_re[simp]:
 rd f x = Nil ⇔ x = Nil
Proof Cases_on ‘x’ >> simp [rd_def]
QED
Theorem globals_re:
 (rwld f w).globals = renv f w.globals
Proof simp [rwld_def]
QED
val ops = [stepK_def,rd_def,rs_def,rr_def,bad_def,liftK_def,effect_def,headD_def,
 tailD_def,pairD_def,numberD_def,ret_def,fail_def,truth_def,equalD_def,rd_equal,
 addD_def,subD_def,mulD_def,lessD_def,globals_re,env_lookup];
Theorem one_re:
 stepK k [rd f x] (rwld f w) = rr f (stepK k [x] w)
Proof
 Cases_on ‘k’ >> Cases_on ‘x’ >> simp ops >>
 TRY (Cases_on ‘ALOOKUP w.globals n’ >> simp ops >> NO_TAC) >> simp [rwld_def,MAP_APPEND,rd_def]
QED
Theorem two_re:
 faithful f ⇒ stepK k [rd f x;rd f y] (rwld f w) = rr f (stepK k [x;y] w)
Proof
 strip_tac >> Cases_on ‘k’ >> simp ops >>
 TRY (simp [rwld_def,MAP_APPEND,rd_def] >> NO_TAC) >>
 Cases_on ‘x’ >> simp ops >> TRY (simp [rwld_def,renv_def] >> NO_TAC) >>
 Cases_on ‘y’ >> simp ops >> rw [checked_def] >> simp (rwld_def::ops)
QED
Theorem step_re:
 faithful f ⇒ stepK k (MAP (rd f) xs) (rwld f w) = rr f (stepK k xs w)
Proof
 strip_tac >> Cases_on ‘xs’
 >- (Cases_on ‘k’ >> simp ops) >>
 Cases_on ‘t’ >- simp [one_re] >>
 Cases_on ‘t'’ >- simp [two_re] >>
 Cases_on ‘k’ >> Cases_on ‘h’ >> simp ops
QED
val _=export_theory();

