open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory LinkTheory CoreReadTheory RawTheory KeysTheory SearchTheory KeySoundTheory
 EffectRowsTheory HeapTheory RetimingTheory FlexRowsTheory DialogTheory AutoEscapeTheory;
val _=new_theory "DirectCert";
val cons0=REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons));
Theorem scan_live:
 ∀vs a. fragment vs a ⇒ scan F (pack (erase a)) []
Proof
 ho_match_mp_tac fragment_ind >> simp [pack_def,erase_def,opTag_def,scan_atom] >>
 rpt strip_tac >> irule scan_compound >> simp [] >>
 irule cons0 >> simp [scan_nil,scan_atom] >> irule cons0 >> simp [scan_nil]
QED
Theorem link_live:
 ∀vs a. fragment vs a ⇒ relates tab (erase a) (pack (erase a)) ∧
    emitK (erase a) = erase a
Proof
 ho_match_mp_tac fragment_ind >>
 simp [pack_def,erase_def,emitK_def,relates_var] >> rpt strip_tac
 >- (irule relates_prim >> simp [] >> irule relates_more >> simp [relates_empty])
 >- (irule relates_invoke >> simp [relates_var] >> irule relates_more >> simp [relates_empty])
 >> irule relates_lam >> simp []
QED
Theorem free_live:
 ∀vs a. fragment vs a ⇒ ∀i. MEM i (used (erase a)) ⇒ MEM i vs
Proof
 ho_match_mp_tac fragment_ind >> simp [erase_def,used_def,MEM_FILTER] >> metis_tac []
QED
Definition inputD_def:
 inputD a = [rowD (Sym 2) (paramsD [113;36]) (pack a)]
End
Definition graphD_def:
 graphD a = enc [rootKey (Sym 1); enc [rowD (rootKey (Sym 1))
                (paramsD [36]) (pack (erase a))]]
End
Definition beforeD_def:
 beforeD a : functions = [(2,[113;36],a)]
End
Definition afterD_def:
 afterD a : functions = [(0,[36],erase a)]
End
Theorem start_bound:
 bound [36] (paramsD [113;36]) (enc [enc [Sym 8;Sym 1];Sym 9])
Proof
 simp [bound_def,paramsD_def,enc_def,REWRITE_RULE [enc_def] binding_static] >>
 irule binding_skip >> simp [binding_dynamic]
QED
Theorem actual_output:
 fragment [36] a ⇒
 generated (inputD a) (Sym 1) (λk h. []) (λk h. paramsD [36])
           (λk h. pack (erase a)) [(rootKey (Sym 1),[])]
Proof
 strip_tac >> ho_match_mp_tac one_row >> simp [scan_live,inputD_def,rootKey_def] >>
 reverse conj_tac >- metis_tac [scan_live] >>
 ho_match_mp_tac selects_found >> conj_tac
 >- (simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty]) >>
 metis_tac [auto_drive,start_bound]
QED
Theorem actual_link:
 fragment [36] a ⇒ linked (graphD a) 0 (afterD a)
Proof
 strip_tac >> simp [graphD_def,afterD_def,enc_def] >> irule link_intro >>
 qexists_tac ‘[(rootKey (Sym 1),0)]’ >> simp [first_key,rowD_def] >>
 irule rowsD_cons >> simp [first_key,rowsD_nil] >> metis_tac [link_live]
QED
Theorem driver_certificate:
 fragment [36] a ⇒
 ∀v. flex (beforeD a) (decodeK (afterD a)) (λl a r b. F)
    [(113,Sym 1);(36,v)] a [(36,v)] (erase a)
Proof
 strip_tac >> gen_tac >> irule auto_flex >> conj_tac >- metis_tac [] >>
 simp [aligned_def,ALOOKUP_def] >> rpt strip_tac >>
 ‘MEM x [36]’ by metis_tac [free_live] >> gvs [ALOOKUP_def]
QED

Theorem auto_generated:
 fragment [36] a ⇒
 calls [F;F;F;F;F] [enc (inputD a);Sym 1] (graphD a) ∧
 (∀g. calls [F;F;F;F;F] [enc (inputD a);Sym 1] g ⇒ g = graphD a) ∧
 linked (graphD a) 0 (afterD a) ∧
 (∀v. flex (beforeD a) (decodeK (afterD a)) (λl a r b. F)
    [(113,Sym 1);(36,v)] a [(36,v)] (erase a))
Proof
 strip_tac >>
 ‘calls [F;F;F;F;F] [enc (inputD a);Sym 1] (graphD a)’ by
    (drule actual_output >> simp [generated_def,graphD_def,recordsD_def,enc_def]) >>
 metis_tac [unique_call,driver_certificate,actual_link]
QED
Theorem auto_clients:
 fragment [36] a ⇒
 ∀v ks out.
  replay (beforeD a) (λk. entryK (beforeD a) 2 [Sym 1;v] k initial) ks out ⇔
  replay (decodeK (afterD a)) (λk. entryK (decodeK (afterD a)) 0 [v] k initial) ks out
Proof
 strip_tac >> rpt gen_tac >>
 drule driver_certificate >> disch_then (qspec_then ‘v’ assume_tac) >>
 ‘emitK (erase a) = erase a’ by metis_tac [link_live] >>
 ‘complete (beforeD a) (decodeK (afterD a)) (λl a r b. F)’ by simp [complete_def] >>
 drule_all (REWRITE_RULE [initial_related] (Q.INST [‘w’ |-> ‘initial’,‘t’ |-> ‘initial’] retimed_clients)) >> simp [entryK_def,initial_related,beforeD_def,afterD_def,decodeK_def]
QED
val _=export_theory();

