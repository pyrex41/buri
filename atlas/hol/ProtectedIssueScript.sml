open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open DialogTheory EscapingTheory EquivarianceTheory ProtectedTheory LinkTheory CoreReadTheory RawTheory ProducingTheory IssuedTheory DirectCertTheory DerivationsTheory ReadyTheory PrimitivesTheory;
val _=new_theory "ProtectedIssue";
Theorem apply_lambda:
 emits oper ns ps h (Cell (Num 0) p) (Cell (Sym 42) args) c ∧
 emits x ns ps h (Cell (Num 0) (Cell (Num 1) p)) v (Sym 116) ⇒
 emits (enc [Sym 126;oper;x]) ns ps h p (enc [Sym 126;Cell (Sym 42) args;v]) (enc [Sym 126;c;Sym 116])
Proof
 strip_tac >> simp [enc_def] >> irule op_proof >> simp [] >>
 qexists_tac ‘Cell (Cell (Sym 42) args) (Cell v Nil)’ >> reverse conj_tac
 >- (irule cons_proof >> simp [] >> irule cons_proof >> simp [nil_proof])
 >> irule plain_call >> simp [plain_def]
QED
Definition proofP_def:
 proofP = let a = enc [Num 0;Sym 2]; b = Cell (Num 0) a;
              c = Cell (Num 0) (Cell (Num 0) b); d = Cell (Num 0) c in
 enc [Sym 126;enc [Sym 173;a;enc [Sym 173;b;
     enc [Sym 126;enc [Sym 173;c;enc [Sym 173;d;Sym 116]];Sym 116]]];Sym 116]
End
val scons=REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons));
Theorem protected_issued:
 wcalls [F;F;F;F;F] [enc (inputD (protect (Var 113)));s]
   (enc [rootKey s;enc [rowD (rootKey s) (paramsD [36]) (pack (protect (Quoted s)))];enc [proofP]])
Proof
 simp [inputD_def] >> irule issue_one >> rpt conj_tac
 >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty])
 >- (simp [protect_def,pack_def,enc_def] >>
     REPEAT (FIRST [irule scan_nil,irule scan_atom,irule scan_quote,irule scons,
             irule scan_compound >> simp [],conj_tac]))
 >> simp [protect_def,pack_def,proofP_def,enc_def,paramsD_def] >>
 REPEAT (FIRST [irule (REWRITE_RULE [enc_def] apply_lambda),
     irule (REWRITE_RULE [enc_def] lam_proof),irule var_proof,conj_tac,
     irule binding_dynamic,irule (REWRITE_RULE [enc_def] binding_static),
     irule binding_skip >> simp []])
QED


Definition targetP_def:
 targetP s : functions = [(0,[36],protect (Quoted s))]
End
Theorem protected_link:
 linked (enc [rootKey s;enc [rowD (rootKey s) (paramsD [36]) (pack (protect (Quoted s)))]]) 0 (targetP s)
Proof
 simp [targetP_def,enc_def] >>
 irule link_intro >> qexists_tac ‘[(rootKey s,0)]’ >> simp [first_key,rowD_def] >>
 irule rowsD_cons >> simp [rowsD_nil,first_key,protect_def,pack_def,enc_def] >>
 REPEAT (FIRST [irule relates_lam,irule relates_more,irule relates_invoke,
   irule relates_quote,irule relates_empty,irule relates_var,conj_tac])
QED
Theorem protected_run:
 faithful f ∧ LIST_REL (respects f) ks js ⇒
 (replay (rprog f (targetP s))
    (λn. entryK (rprog f (targetP s)) 0 [rd f x] n initial) js out ⇔
  ∃xs. replay (beforeD (protect (Var 113)))
    (λn. entryK (beforeD (protect (Var 113))) 2 [s;x] n initial) ks xs ∧ out = logR f xs)
Proof
 strip_tac >>
 mp_tac (Q.INST [‘p’|->‘beforeD (protect (Var 113))’,‘q’|->‘targetP s’,
    ‘s’|->‘s’,‘f’|->‘f’,‘x’|->‘x’,‘ks’|->‘ks’,‘js’|->‘js’,‘out’|->‘out’] protected_escape) >>
 simp [entryK_def,rprog_def,renv_def,targetP_def,beforeD_def,ALOOKUP_def,EquivarianceTheory.initial_re]
QED
val _=export_theory();
