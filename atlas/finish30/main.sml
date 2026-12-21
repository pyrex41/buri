val _=new_theory "Atlas30";
(* An interpreter at the Atlas ABI interprets a datum as a program.
   Admission checks the source call frame, before any specialization. *)
val interp30=Define ‘specInterpreter i ⇔ allocationWF i’;
val adm30=Define ‘specAdmissible i p ⇔ ∃u v a. u ≠ v ∧
 ALOOKUP (srcJ sourceO i) 2 = SOME ([u;v],a) ∧
 ∀x n. goK (srcJ sourceO i) 2 [p;x] n initial =
 evalK (srcJ sourceO i) n [(u,p);(v,x)] a initial’;
val sourceDistinct=prove(
 “specWF i ∧ ALOOKUP (defsE i) f=SOME (formalsE vs,e) ⇒ ALL_DISTINCT vs”,
 rw [specWF_def] >> fs [] >>
 ‘MEM (f,formalsE vs,e) ds’ by metis_tac [ALOOKUP_MEM] >>
 res_tac >> metis_tac [formalsJ,formalsE_def]);
val admission30=prove(
 “∀i p. specInterpreter i ⇒ specAdmissible i p”,
 simp [interp30,allocationWF_def,adm30] >> rpt gen_tac >> strip_tac >>
 ‘∃u v a. ALOOKUP (defsE i) 2=SOME (formalsE [u;v],a)’ by
 (fs [specWF_def,formalsE_def] >> metis_tac []) >>
 drule_all sourceDistinct >> simp [] >> strip_tac >>
 ‘ALOOKUP (srcJ sourceO i) 2=SOME ([u;v],sourceO 2 a)’ by (simp [srcJ_def] >> metis_tac [sourceJ]) >>
 qexistsl_tac [‘u’,‘v’,‘sourceO 2 a’] >> simp [goK_def]);
val choose30=Define ‘specS i p = @r. ∃d. specOnline i p r d’;
val obs30sym=prove(“specObsEq x y ⇒ specObsEq y x”,
 Cases_on ‘x’ >> Cases_on ‘y’ >> simp [specObsEq_def] >> metis_tac []);
val exact30=prove(
 “∀i p. specInterpreter i ⇒ ∃d. (∀a b. specOnline i p a b ⇔ a=specS i p ∧ b=d) ∧
 specCheck i p (specS i p) d ∧
 (∀x. specObsEq (specRun (specS i p) [x]) (specRun i [p;x]))”,
 simp [interp30] >> rpt strip_tac >>
 mp_tac (Q.SPECL [‘i’,‘p’] universal_supercompiler_correctness) >>
 simp [] >> strip_tac >> qexists_tac ‘d’ >> simp [choose30] >>
 metis_tac [obs30sym]);
