open HolKernel Parse boolLib bossLib listTheory alistTheory pred_setTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory AgendaTheory RawTheory KeysTheory SearchTheory
 KeySoundTheory LinkTheory CoreReadTheory AllKeysTheory SyntaxRowsTheory SymbolicRowsTheory
 RowMachineTheory LoopRowsTheory;
val _=new_theory "EffectRows";
Definition send_def:
 send e = Prim PerformK (More e (Lit Nil))
End
Definition sendP_def:
 sendP = [rowD (Sym 2) (paramsD [113;36]) (pack (send (Var 113)))]
End
Definition sendB_def:
 sendB s = enc [Sym 43;enc [Sym 8;s]]
End
Theorem one_row:
 selects p (rootKey s) (Cell (rootKey s) Nil) args b ∧ scan F b [] ∧ p ≠ [] ⇒
 generated p s (λk h. []) (λk h. args) (λk h. b) [(rootKey s,[])]
Proof
 strip_tac >>
 ‘0 < LENGTH p’ by (Cases_on ‘p’ >> gvs []) >>
 ‘local_steps p (λk h. []) {(rootKey s,[])} (λk h. args) (λk h. b)’ by
   (simp [local_steps_def,closed_def,enc_def] >> rpt strip_tac >> gvs []
    >- metis_tac [select_run] >>
    mp_tac (Q.INST [‘next’ |-> ‘λk h. []’,‘e’ |-> ‘b’,
                     ‘k’ |-> ‘rootKey s’,‘h’ |-> ‘[]’] collect_run) >>
    simp [enc_def] >> metis_tac []) >>
 simp [generated_def,enc_def] >> irule main_run >> irule start_run >>
 drule visit_run >>
 disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘[(rootKey s,[])]’] mp_tac) >>
 impl_tac >- (simp [] >> irule visit_expand >> simp [children_def,visit_stop]) >>
 simp [recordsD_def,INSERT_SUBSET]
QED
Theorem send_generated:
 generated sendP s (λk h. []) (λk h. paramsD [36]) (λk h. sendB s) [(rootKey s,[])]
Proof
 ho_match_mp_tac one_row >> simp [sendP_def,sendB_def,send_def,pack_def,opTag_def,rootKey_def,paramsD_def,enc_def] >>
 conj_tac
 >- (ho_match_mp_tac (REWRITE_RULE [enc_def] selects_found) >> conj_tac
     >- (irule (REWRITE_RULE [enc_def] parametersD_static) >>
          simp [parametersD_dynamic,parametersD_empty]) >>
     irule (REWRITE_RULE [enc_def] driving_perform) >>
     irule drive_lookup >> simp [REWRITE_RULE [enc_def] binding_static]) >>
 irule scan_compound >> simp [] >>
 irule (REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons))) >>
 simp [scan_nil,scan_quote]
QED

Theorem send_scan:
 scan F (sendB s) []
Proof
 simp [sendB_def,enc_def] >> irule scan_compound >> simp [] >>
 irule (REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons))) >>
 simp [scan_nil,scan_quote]
QED
Theorem send_table:
 checked_table (λn. []:bool list) (λi. []:bool list) (λk. 0) [(rootKey s,0)] sendP
   [([],[113;36],send (Var 113))] [([],[36],send (Quoted s))] (λk h. [])
   (λk h. paramsD [36]) (λk h. sendB s) [(rootKey s,[])]
Proof
 simp [checked_table_def] >> rpt strip_tac >> gvs [] >>
 qexistsl_tac [‘2’,‘[quoteD s;Sym 9]’] >>
 simp [ALOOKUP_def,sendP_def,first_key,send_scan,loop_prune] >>
 rpt conj_tac
 >- simp [rootKey_def,quoteD_def,enc_def]
 >- (qexistsl_tac [‘s’,‘[Nil]’] >> simp [holds_literal,holds_any])
 >- (simp [sendB_def,send_def,enc_def] >>
     irule relates_prim >> simp [opTag_def] >> irule relates_more >> simp [relates_quote,relates_empty])
 >- (simp [paramsD_def,quoteD_def,enc_def] >>
     irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty]) >>
 simp [send_def] >> irule template_prim >> irule template_more >>
 simp [template_nil] >> irule template_const >> irule known_value_static >> simp [ALOOKUP_def]
QED
Theorem send_entry:
 ∀s n x cb. run (executable (λi. []) [([],[36],send (Quoted s))]) n [] [x] cb =
 run (executable (λi. []) [([],[113;36],send (Var 113))]) n [] [s;x] cb
Proof gen_tac >> mp_tac (MATCH_MP checked_entry (CONJ send_generated send_table)) >> simp []
QED
Theorem send_effect:
 ∀s n x cb. run (executable (λi. []) [([],[36],send (Quoted s))]) (SUC n) [] [x] cb =
 ([s],OK (Num 0))
Proof simp [send_entry,run_def,executable_def,ALOOKUP_def,send_def,meaning_def,values_def,bind_ret,operate_def,effect_def]
QED

Theorem send_index:
 indexed T [(0,[36],send (Quoted s))] (λi. []) [([],[36],send (Quoted s))]
Proof
 simp [indexed_def,ALOOKUP_def,send_def] >> rw [] >> gvs [] >>
 irule scoped_prim >> simp [scoped_more,scoped_quote,scoped_lit]
QED
Theorem send_observation:
 ∀s x w obs. completes (decodeK [(0,[36],send (Quoted s))]) 0 [x] w obs ⇔
             obs = (w.events ++ [s],OK (Num 0))
Proof
 rpt gen_tac >>
 ‘∀n. bounds F n w
    (run (executable (λi. []) [([],[36],send (Quoted s))]) n [] [x] unused)
    (λm. goK (decodeK [(0,[36],send (Quoted s))]) 0 [x] m w)’ by
   (gen_tac >> mp_tac (MATCH_MP machine_rows send_index) >>
    disch_then (qspecl_then [‘n’,‘0’,‘[36]’,‘send (Quoted s)’] mp_tac) >>
    simp [code_def,ALOOKUP_def,normal_def] >>
    disch_then (qspecl_then [‘[x]’,‘w’] mp_tac) >> simp []) >>
 drule (BETA_RULE (Q.INST [‘a’|->‘λn. run (executable (λi. []) [([],[36],send (Quoted s))]) n [] [x] unused’] limits)) >>
 disch_then (fn th=> PURE_ONCE_REWRITE_TAC [th]) >>
 eq_tac >> strip_tac
 >- (Cases_on ‘n’ >> gvs [send_effect,CONJUNCT1 run_def]) >>
 qexists_tac ‘SUC 0’ >> simp [send_effect]
QED
Theorem send_source_index:
 indexed F [(2,[113;36],send (Var 113))] (λi. []) [([],[113;36],send (Var 113))]
Proof
 simp [indexed_def,ALOOKUP_def,send_def] >> rw [] >> gvs [] >>
 irule scoped_prim >> simp [scoped_more,scoped_var,scoped_lit]
QED
Theorem send_by_syntax:
 ∀s x w obs.
 completes [(2,[113;36],send (Var 113))] 2 [s;x] w obs ⇔
 completes (decodeK [(0,[36],send (Quoted s))]) 0 [x] w obs
Proof
 rpt gen_tac >>
 mp_tac (Q.INST [‘prog’ |-> ‘sendP’,‘s’ |-> ‘s’,‘next’ |-> ‘λk h. []’,
   ‘pars’ |-> ‘λk h. paramsD [36]’,‘body’ |-> ‘λk h. sendB s’,‘out’ |-> ‘[(rootKey s,[])]’,
   ‘src’ |-> ‘λn. []’,‘adr’ |-> ‘λi. []’,‘ix’ |-> ‘λk. 0’,‘tab’ |-> ‘[(rootKey s,0)]’,
   ‘orig’ |-> ‘[([],[113;36],send (Var 113))]’,‘resid’ |-> ‘[([],[36],send (Quoted s))]’,
   ‘p’ |-> ‘[(2,[113;36],send (Var 113))]’,‘q’ |-> ‘[(0,[36],send (Quoted s))]’,
   ‘i’ |-> ‘2’,‘ps’ |-> ‘[quoteD s;Sym 9]’,‘vs’ |-> ‘[s;x]’,‘us’ |-> ‘[113;36]’,
   ‘ts’ |-> ‘[36]’,‘e’ |-> ‘send (Var 113)’,‘d’ |-> ‘send (Quoted s)’] generated_heap) >>
 simp [send_generated,send_table,send_source_index,send_index,holds_literal,holds_any] >>
 simp [rootKey_def,quoteD_def,enc_def,ALOOKUP_def,staticD_def,prune_def]
QED
val _=export_theory();
