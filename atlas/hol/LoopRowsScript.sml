open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory LinkTheory CoreReadTheory RawTheory KeysTheory SearchTheory
 KeySoundTheory AllKeysTheory SyntaxRowsTheory SymbolicRowsTheory RecursiveTheory;
val _=new_theory "LoopRows";
Definition loopE_def:
 loopE = IfK (Var 36) (Var 113) (Named 2 (More (Var 113) (More (Var 36) (Lit Nil))))
End
Definition loopD_def:
 loopD s = IfK (Var 36) (Quoted s) (Edge 0 (More (Var 36) (Lit Nil)))
End
Definition loopB_def:
 loopB s = enc [Sym 15;Sym 36;enc [Sym 8;s];enc [Sym 39;rootKey s;enc [Sym 36];Sym 72]]
End
Definition loopP_def:
 loopP = [rowD (Sym 2) (paramsD [113;36]) (pack loopE)]
End
Theorem loop_generated:
 generated loopP s (λk h. [rootKey s]) (λk h. paramsD [36]) (λk h. loopB s) [(rootKey s,[]:datum list)]
Proof
 simp [generated_def,recordsD_def] >>
 mp_tac (SPEC “s:datum” (GEN_ALL generated_loop)) >>
 simp [loopP_def,loopE_def,loopB_def,loopSource_def,loopGraph_def,rawCode_def,pack_def,rowD_def,enc_def,paramsD_def]
QED
Theorem loop_scanned:
 scan F (loopB s) [rootKey s]
Proof
 simp [loopB_def,enc_def] >> irule scan_compound >> simp [] >>
 irule (REWRITE_RULE [APPEND_NIL] (Q.INST [‘xs’|->‘[]’] (SPEC_ALL scan_cons))) >>
 simp [scan_atom] >>
 irule (REWRITE_RULE [APPEND_NIL] (Q.INST [‘xs’|->‘[]’] (SPEC_ALL scan_cons))) >>
 simp [scan_quote] >>
 irule (REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons))) >>
 simp [scan_nil] >> irule scan_edge >>
 irule (REWRITE_RULE [APPEND] (Q.INST [‘ys’|->‘[]’] (SPEC_ALL scan_cons))) >>
 simp [scan_nil,scan_atom]
QED
Theorem loop_template:
 template (λk. 0) [rootKey s] [(113,quoteD s);(36,Sym 9)] NONE loopE (loopD s)
Proof
 simp [loopE_def,loopD_def] >> ho_match_mp_tac template_cond >> rpt conj_tac
 >- (irule template_var >> qexists_tac ‘Sym 9’ >> simp [ALOOKUP_def,staticD_def,quoteD_def])
 >- (irule template_const >> irule known_value_static >> simp [ALOOKUP_def]) >>
 irule template_call >> qexists_tac ‘[quoteD s;Sym 9]’ >>
 simp [] >> conj_tac >- simp [rootKey_def,quoteD_def,enc_def] >>
 ho_match_mp_tac template_erase >> conj_tac >- (irule known_value_static >> simp [ALOOKUP_def]) >>
 irule template_keep >> simp [template_empty] >>
 irule template_var >> qexists_tac ‘Sym 9’ >> simp [ALOOKUP_def,staticD_def,quoteD_def]
QED
Theorem loop_prune:
 prune [quoteD s;Sym 9] [113;36] = [36:num]
Proof simp [prune_def,staticD_def,quoteD_def]
QED
Theorem loop_table:
 checked_table (λn. []:bool list) (λi. []:bool list) (λk. 0) [(rootKey s,0)] loopP
   [([],[113;36],loopE)] [([],[36],loopD s)] (λk h. [rootKey s])
   (λk h. paramsD [36]) (λk h. loopB s) [(rootKey s,[]:datum list)]
Proof
 simp [checked_table_def] >> rpt strip_tac >> gvs [] >>
 qexistsl_tac [‘2’,‘[quoteD s;Sym 9]’] >>
 simp [ALOOKUP_def,loopP_def,first_key,loop_scanned,loop_prune,loop_template] >>
 rpt conj_tac
 >- simp [rootKey_def,quoteD_def,enc_def]
 >- (qexistsl_tac [‘s’,‘[Nil]’] >> simp [holds_literal,holds_any])
 >- (simp [loopB_def,loopD_def,enc_def] >>
     irule relates_cond >> simp [relates_var,relates_quote] >>
     irule relates_edge >> simp [first_key] >> irule relates_more >> simp [relates_var,relates_empty])
 >- (simp [paramsD_def,quoteD_def,enc_def] >>
     irule (REWRITE_RULE [enc_def] parametersD_static) >>
     simp [parametersD_dynamic,parametersD_empty])
QED
Theorem actual_loop:
 ∀s n x cb.
 run (executable (λi. []) [([],[36],loopD s)]) n [] [x] cb =
 run (executable (λi. []) [([],[113;36],loopE)]) n [] [s;x] cb
Proof
 gen_tac >> mp_tac (MATCH_MP checked_entry (CONJ loop_generated loop_table)) >> simp []
QED
val _=export_theory();
