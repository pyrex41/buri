open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory RelabelTheory;
open ShieldTheory AnchorsTheory LinkTheory CoreReadTheory RawTheory ProducingTheory IssuedTheory DirectCertTheory DerivationsTheory ReadyTheory PrimitivesTheory NoFoldTheory ActiveKeysTheory;
open ShieldDriveTheory WorkProofTheory AgendaTheory ActiveSearchTheory pred_setTheory;
val _=new_theory "Lifted";
Theorem two_rows:
 key ≠ rootKey s ∧
 planned p (rootKey s) (history p (rootKey s) []) args edge ∧
 planned p key (history p key [rootKey s]) Nil body ∧
 scan F edge [key] ∧ scan F body [] ⇒
 ∃u v.
 justified p (rootKey s) (history p (rootKey s) []) args edge u ∧
 justified p key (history p key [rootKey s]) Nil body v ∧
 (∀z. wcalls [F;F;F;F;F] [enc p;s] z ⇔
   z = enc [rootKey s; enc [rowD key Nil body;rowD (rootKey s) args edge];enc [v;u]])
Proof
 strip_tac >> imp_res_tac produce_row >>
 rename1 ‘justified p (rootKey s) _ _ _ u’ >>
 rename1 ‘justified p key _ Nil _ v’ >>
 qexistsl_tac [‘u’,‘v’] >> simp [] >>
 qabbrev_tac ‘next = λk h:datum list. if k = key then [] else [key]’ >>
 qabbrev_tac ‘f = λk h:datum list. if k = key then Nil else args’ >>
 qabbrev_tac ‘g = λk h:datum list. if k = key then body else edge’ >>
 qabbrev_tac ‘d = λk h:datum list. if k = key then v else u’ >>
 qabbrev_tac ‘a = {(rootKey s,[]);(key,[rootKey s])}’ >>
 qabbrev_tac ‘out = [(key,[rootKey s]);(rootKey s,[])]’ >>
 ‘visit next [(rootKey s,[])] [] out’ by
 (irule visit_expand >> simp [children_def,Abbr‘next’] >>
  irule visit_expand >> simp [children_def,Abbr‘out’,visit_stop]) >>
 ‘w_local_steps p next a f g d’ by
 (simp [w_local_steps_def,closed_def,Abbr‘a’,Abbr‘next’,Abbr‘f’,Abbr‘g’,Abbr‘d’] >>
  imp_res_tac execute_row >> rpt strip_tac >> gvs [history_def]) >>
 ‘wcalls [F;F;F;F;F] [enc p;s] (enc [rootKey s;recordsD f g out;certs d out])’ by
 (irule w_main_run >> irule run_start >> qexists_tac ‘w_recordsD f g d out’ >>
  reverse conj_tac >- metis_tac [work_bundle,finish_bundle] >>
  drule w_visit_run >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
  simp [w_recordsD_def,INSERT_SUBSET,tasks_def,enc_def,Abbr‘a’]) >>
 fs [Abbr‘out’,Abbr‘f’,Abbr‘g’,Abbr‘d’,recordsD_def,certs_def,enc_def] >>
 ‘rootKey s ≠ key’ by metis_tac [] >> fs [] >> metis_tac [w_unique_call]
QED
Definition siteKey_def:
 siteKey i = enc [Sym i;Nil]
End
Definition dispatch_def:
 dispatch i j = enc [Sym 39;siteKey i;Nil;Sym j]
End
Theorem site_enter:
 i ≠ 2 ⇒ ∃j. MEM j [32;72;82] ∧
 derives F (pack (Named i (Lit Nil))) ns ps (enc [rootKey s]) (dispatch i j)
Proof
 strip_tac >>
 mp_tac (Q.INST [‘k’|->‘rootKey s’,‘h’|->‘[]’,‘xs’|->‘[]’,‘ys’|->‘[]’,
   ‘ps’|->‘[]’,‘f’|->‘Sym i’] enter_ok) >>
 impl_tac >- (simp [ancestor_def,rootKey_def] >>
 qexistsl_tac [‘Sym 2’,‘[enc [Sym 8;s];Sym 9]’] >> simp []) >>
 simp [] >> rpt strip_tac >> gvs [edgeD_def,prune_def,enc_def] >>
 FIRST (map (fn j => qexists_tac j >> simp [pack_def,dispatch_def,siteKey_def,enc_def] >>
 irule derives_enter >> qexists_tac ‘Nil’ >> simp [derives_nil] >> NO_TAC) [‘32’,‘72’,‘82’])
QED
Definition siteInput_def:
 siteInput i a = [rowD (Sym 2) (paramsD [113;36]) (pack (Named i (Lit Nil)));
                  rowD (Sym i) Nil (pack (shield F a))]
End
Definition siteRows_def:
 siteRows i a s j = enc [rowD (siteKey i) Nil (pack (shield T a));
                      rowD (rootKey s) (paramsD [36]) (dispatch i j)]
End
Theorem site_rows:
 higher [] a ∧ i ≠ 2 ⇒
 ∃j u v. MEM j [32;72;82] ∧
 justified (siteInput i a) (rootKey s) (enc [rootKey s]) (paramsD [36]) (dispatch i j) u ∧
 justified (siteInput i a) (siteKey i) (enc [siteKey i;rootKey s]) Nil (pack (shield T a)) v ∧
 (∀z. wcalls [F;F;F;F;F] [enc (siteInput i a);s] z ⇔ z = enc [rootKey s;siteRows i a s j;enc [v;u]])
Proof
 strip_tac >>
 mp_tac (Q.INST [‘s’|->‘s’,‘i’|->‘i’,‘ns’|->‘paramsD [113;36]’,‘ps’|->‘enc [enc [Sym 8;s];Sym 9]’] site_enter) >>
 impl_tac >- simp [] >> strip_tac >> qexists_tac ‘j’ >> ASM_REWRITE_TAC [siteRows_def] >>
 ‘history (siteInput i a) (siteKey i) [rootKey s] = enc [siteKey i;rootKey s] ∧
  history (siteInput i a) (rootKey s) [] = enc [rootKey s]’ by simp [history_def,siteInput_def,enc_def] >>
 mp_tac (Q.INST [‘args’|->‘paramsD [36]’,‘edge’|->‘dispatch i j’,
 ‘body’|->‘pack (shield T a)’,‘p’|->‘siteInput i a’,‘s’|->‘s’,‘key’|->‘siteKey i’] two_rows) >>
 ASM_REWRITE_TAC [] >> disch_then match_mp_tac >> rpt conj_tac
 >- simp [siteKey_def,rootKey_def,enc_def]
 >- (simp [siteInput_def,rootKey_def] >> irule planned_here >> fs [rootKey_def] >>
    simp [paramsD_def,enc_def] >> irule (REWRITE_RULE [enc_def] parametersD_static) >>
    simp [parametersD_dynamic,parametersD_empty])
 >- (simp [siteInput_def,siteKey_def] >> irule planned_later >> simp [] >>
    irule planned_here >> simp [parametersD_empty] >> irule compiled >> qexists_tac ‘[]’ >> simp [slots_def])
 >- (simp [dispatch_def,enc_def] >> irule scan_edge >> simp [scan_nil])
 >> metis_tac [scan_pack,shield_higher]
QED

open EmitShieldTheory FlexRowsTheory EscapingTheory EquivarianceTheory DialogTheory;
Definition siteSource_def:
 siteSource i a : functions = [(2,[113;36],Named i (Lit Nil));(i,[],shield F a)]
End
Definition siteIR_def:
 siteIR a : functions = [(0,[],shield T a);(1,[36],Edge 0 (Lit Nil))]
End
Definition rowsRel_def:
 rowsRel a l b r c ⇔ l = [] ∧ r = [] ∧ b = emitK (shield F a) ∧ c = emitK (shield T a)
End
Theorem helper_complete:
 higher [] a ⇒ complete p q (rowsRel a)
Proof
 simp [complete_def,rowsRel_def] >> rpt strip_tac >> gvs [] >>
 irule emit_flex >> simp [agree_def] >>
 conj_tac >- metis_tac [by_construction] >> rpt strip_tac >> imp_res_tac no_new >> imp_res_tac scope_higher >> fs []
QED
Theorem root_certificate:
 i ≠ 2 ⇒
 flex (decodeK (siteSource i a)) (decodeK (siteIR a)) (rowsRel a) l
 (Named i (Lit Nil)) r (Named 0 (Lit Nil))
Proof
 strip_tac >> irule flex_call >> simp [siteSource_def,siteIR_def,decodeK_def,emitK_def,ALOOKUP_def,rowsRel_def] >>
 irule flex_value >> simp [leaf_def]
QED
Theorem link_site:
 higher [] a ∧ i ≠ 2 ∧ MEM j [32;72;82] ⇒ linked (enc [rootKey s;siteRows i a s j]) 1 (siteIR a)
Proof
 strip_tac >> simp [siteRows_def,siteIR_def,enc_def] >> irule link_intro >>
 qexists_tac ‘[(siteKey i,0);(rootKey s,1)]’ >>
 simp [resolves_def,siteKey_def,rootKey_def,enc_def,rowD_def] >>
 irule rowsD_cons >> simp [first_key,paramsD_def] >> conj_tac
 >- (irule link_pack >> qexists_tac ‘[]’ >> simp [shield_higher])
 >> irule rowsD_cons >> simp [paramsD_def,rowsD_nil,resolves_def,dispatch_def,siteKey_def,rootKey_def,enc_def] >>
 irule relates_edge >> fs [first_key,relates_empty]
QED
Theorem site_run:
 higher [] a ∧ i ≠ 2 ∧ faithful f ∧ LIST_REL (respects f) ks js ⇒
 (replay (rprog f (decodeK (siteIR a)))
    (λn. entryK (rprog f (decodeK (siteIR a))) 1 [rd f x] n initial) js out ⇔
  ∃xs. replay (decodeK (siteSource i a))
    (λn. entryK (decodeK (siteSource i a)) 2 [s;x] n initial) ks xs ∧ out = logR f xs)
Proof
 strip_tac >>
 mp_tac (Q.INST [‘p’|->‘decodeK (siteSource i a)’,‘q’|->‘decodeK (siteIR a)’,‘N’|->‘rowsRel a’,
   ‘l’|->‘[(113,s);(36,x)]’,‘r’|->‘[(36,x)]’,‘w’|->‘initial’,‘t’|->‘initial’,
   ‘a’|->‘Named i (Lit Nil)’,‘b’|->‘Named 0 (Lit Nil)’,‘f’|->‘f’,
   ‘ks’|->‘ks’,‘js’|->‘js’,‘out’|->‘out’] escaping_sound) >>
 impl_tac >- simp [helper_complete,root_certificate,initial_related] >>
 simp [entryK_def,rprog_def,renv_def,siteSource_def,siteIR_def,decodeK_def,emitK_def,ALOOKUP_def,initial_re]
QED
val _=export_theory();



