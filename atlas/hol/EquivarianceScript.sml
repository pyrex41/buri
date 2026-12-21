open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open RelabelFactsTheory RelabelOpsTheory;
val _=new_theory "Equivariance";
Theorem renv_cons:
 renv f ((i,x)::l) = (i,rd f x)::renv f l
Proof simp [renv_def]
QED
val red = [re_def,rr_def,rs_def,rd_def,env_lookup,heap_lookup,code_lookup,close_re,
           GSYM renv_cons,args_re,step_re,bad_re];
val chain = irule next_re >> rpt gen_tac >> simp red;
Theorem eval_re:
 faithful f ⇒ ∀n l e w.
 evalK (rprog f p) n (renv f l) (re f e) (rwld f w) =
 rr f (evalK p n l e w)
Proof
 strip_tac >> Induct >- simp [evalK_def,rr_def,rs_def] >>
 ‘∀l x y w. evalK (rprog f p) n (renv f l) (Enter (rd f x) (rd f y)) (rwld f w) =
      rr f (evalK p n l (Enter x y) w)’ by metis_tac [re_def] >>
 ‘∀l i a w. evalK (rprog f p) n (renv f l) (Named i (re f a)) (rwld f w) =
      rr f (evalK p n l (Named i a) w)’ by metis_tac [re_def] >>
 rpt gen_tac >> Cases_on ‘e’ >> simp (evalK_def::red) >> REPEAT chain
 >- (Cases_on ‘ALOOKUP l n'’ >> simp red)
 >- rw []
 >- (Cases_on ‘evalK p n l e' w’ >> Cases_on ‘q’ >> simp red >>
     chain >> first_x_assum (qspecl_then [‘l’,‘v’,‘Cell d Nil’,‘w'’] mp_tac) >> simp red)
 >- (Cases_on ‘ALOOKUP p n'’ >> simp red >> PairCases_on ‘x’ >> simp red >> rw [zip_re])
 >> Cases_on ‘d’ >> simp red >> Cases_on ‘ALOOKUP w.heap n'’ >> simp red >> PairCases_on ‘x’ >>
 Cases_on ‘x0’ >> Cases_on ‘d0’ >> simp red >> rw [] >> TRY chain
QED
Theorem enter_re:
 faithful f ⇒ evalK (rprog f p) n [] (Enter (rd f x) (rd f xs)) (rwld f w) =
 rr f (evalK p n [] (Enter x xs) w)
Proof
 strip_tac >> drule (Q.INST [‘p’|->‘p’] eval_re) >>
 disch_then (qspecl_then [‘p’,‘n’,‘[]’,‘Enter x xs’,‘w’] mp_tac) >> simp [re_def,renv_def]
QED
Theorem initial_re[simp]:
 rwld f initial = initial
Proof simp [initial_def,rwld_def,renv_def]
QED
val _=export_theory();


