open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open RawTheory CoreReadTheory LinkTheory ProducingTheory IssuedTheory DirectCertTheory GrammarTheory EveryRowTheory;
val _=new_theory "CaptureBoundary";
Definition nested_def:
 nested e = Lam 0 (SOME 60) (Lam 1 (SOME 36) e)
End
Definition sourceN_def:
 sourceN = nested (Var 113)
End
Definition destN_def:
 destN = nested (Quoted (Sym 1))
End
Definition graphN_def:
 graphN = enc [rootKey (Sym 1);enc [rowD (rootKey (Sym 1)) (paramsD [36]) (pack destN)]]
End
Definition proofN_def:
 proofN = enc [Sym 173;enc [Sym 2];enc [Sym 173;enc [Num 0;Sym 2];Sym 116]]
End
Theorem nested_wf:
 wellformed (inputD sourceN) [(Sym 2,2)]
Proof
 simp [wellformed_def,inputD_def,sourceN_def,nested_def,paramsD_def,pack_def] >>
 mp_tac (Q.INST [‘vs’|->‘[113;36]’,‘i’|->‘2’,‘sigs’|->‘[(Sym 2,2)]’,‘e’|->‘pack sourceN’,‘ds’|->‘[]’,‘ss’|->‘[]’] (SPEC_ALL tableOK_cons)) >>
 simp [formals_def,tableOK_nil,enc_def,sourceN_def,nested_def,pack_def] >> disch_then match_mp_tac >>
 irule (REWRITE_RULE [enc_def] syntax_lam) >> irule (REWRITE_RULE [enc_def] syntax_lam) >>
 irule syntax_var >> simp []
QED
val scons=REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons));
Theorem nested_issued:
 wcalls [F;F;F;F;F] [enc (inputD sourceN);Sym 1]
   (enc [rootKey (Sym 1);enc [rowD (rootKey (Sym 1)) (paramsD [36]) (pack destN)];enc [proofN]])
Proof
 simp [inputD_def] >> irule issue_one >> rpt conj_tac
 >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty])
 >- (simp [destN_def,nested_def,pack_def] >>
     REPEAT (irule scan_compound >> simp [] >> irule scons >> simp [scan_atom] >>
       irule scons >> simp [scan_nil]) >> simp [scan_quote])
 >> simp [sourceN_def,destN_def,nested_def,pack_def,proofN_def,enc_def,paramsD_def] >>
 irule (REWRITE_RULE [enc_def] lam_proof) >> irule (REWRITE_RULE [enc_def] lam_proof) >>
 irule var_proof >> irule binding_skip >> simp [] >> irule binding_skip >>
 simp [REWRITE_RULE [enc_def] binding_static]
QED
Theorem nested_link:
 linked graphN 0 (afterD destN)
Proof
 simp [graphN_def,afterD_def,enc_def,AutoEscapeTheory.erase_def,destN_def,nested_def] >>
 irule link_intro >> qexists_tac ‘[(rootKey (Sym 1),0)]’ >> simp [first_key,rowD_def] >>
 irule rowsD_cons >> simp [rowsD_nil,first_key,pack_def] >>
 irule relates_lam >> irule relates_lam >> simp [relates_quote]
QED
Definition twice_def:
 twice p x =
 let f = FST x; w = SND x in
 case f of OK v =>
   (let y = evalK p 2 [] (Enter v (Cell Nil Nil)) w in
    (FST y,FST (evalK p 2 [] (Enter v (Cell Nil Nil)) (SND y))))
 | _ => (Timeout,Timeout)
End
Theorem alias_counterexample:
 twice (beforeD sourceN) (entryK (beforeD sourceN) 2 [Sym 1;Nil] 1 initial) =
 (OK (Proc 3),OK (Proc 5)) ∧
 twice (decodeK (afterD destN)) (entryK (decodeK (afterD destN)) 0 [Nil] 1 initial) =
 (OK (Proc 2),OK (Proc 2)) ∧
 ¬∃R. bij R ∧ related R (Proc 3) (Proc 2) ∧ related R (Proc 5) (Proc 2)
Proof
 rpt conj_tac >> TRY (EVAL_TAC >> NO_TAC) >> metis_tac [preserves_alias,datum_11,DECIDE “3 ≠ 5:num”]
QED
val _=export_theory();



