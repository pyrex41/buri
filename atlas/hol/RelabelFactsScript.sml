open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;

val _=new_theory "RelabelFacts";
Theorem addr_inj:
 faithful f ⇒ (addr f i = addr f j ⇔ i=j)
Proof mp_tac (Q.INST [‘x’|->‘Proc i’,‘y’|->‘Proc j’] rd_equal) >> PURE_REWRITE_TAC [rd_def,datum_11] >> simp []
QED
Theorem env_lookup:
 ∀l. ALOOKUP (renv f l) i = OPTION_MAP (rd f) (ALOOKUP l i)
Proof
 Induct >> simp [renv_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [renv_def,ALOOKUP_def] >> rw []
QED
Theorem code_lookup:
 ∀p. ALOOKUP (rprog f p) i = OPTION_MAP (λ(vs,e). (vs,re f e)) (ALOOKUP p i)
Proof
 Induct >> simp [rprog_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [rprog_def,ALOOKUP_def] >> rw []
QED
Theorem heap_lookup:
 faithful f ⇒
 ALOOKUP (rwld f w).heap (addr f i) =
 OPTION_MAP (λ(v,a,l). (v,re f a,renv f l)) (ALOOKUP w.heap i)
Proof
 simp [rwld_def] >> strip_tac >> SPEC_TAC (“(w:world).heap”,“hs:heapK”) >> Induct >> simp [] >>
 gen_tac >> PairCases_on ‘h’ >> simp [ALOOKUP_def,addr_inj] >> rw []
QED
Theorem used_re[simp]:
 ∀a. used (re f a) = used a
Proof Induct >> simp [used_def,re_def]
QED
Theorem cap_re:
 ∀l. FILTER (λp. MEM (FST p) vs) (renv f l) =
 renv f (FILTER (λp. MEM (FST p) vs) l)
Proof
 Induct >> simp [renv_def] >> gen_tac >> PairCases_on ‘h’ >> fs [renv_def] >> rw []
QED
Theorem renv_empty[simp]:
 renv f l = [] ⇔ l = []
Proof simp [renv_def]
QED
Theorem close_re:
 closeK (f s) v (re f a) (renv f l) (rwld f w) = rr f (closeK s v a l w)
Proof
 simp [closeK_def,cap_re,used_def] >> rw [] >>
 simp [rwld_def,rs_def,rd_def,rr_def]
QED
Theorem args_re:
 ∀x. argsK (rd f x) = MAP (rd f) (argsK x)
Proof Induct >> simp [argsK_def,rd_def]
QED
Theorem zip_re:
 ∀vs xs. LENGTH vs = LENGTH xs ⇒
 ZIP (vs,MAP (rd f) xs) = renv f (ZIP (vs,xs))
Proof Induct >> Cases_on ‘xs’ >> fs [renv_def]
QED
Theorem next_re:
 (∀v w. g (rd f v) (rwld f w) = rr f (k v w)) ⇒
 nextK (rr f x) g = rr f (nextK x k)
Proof Cases_on ‘x’ >> Cases_on ‘q’ >> simp [rr_def,nextK_def,rs_def]
QED
Theorem bad_re:
 bad (rwld f w) = rr f (bad w)
Proof simp [bad_def,rr_def,rs_def,rd_def]
QED
val _=export_theory();



